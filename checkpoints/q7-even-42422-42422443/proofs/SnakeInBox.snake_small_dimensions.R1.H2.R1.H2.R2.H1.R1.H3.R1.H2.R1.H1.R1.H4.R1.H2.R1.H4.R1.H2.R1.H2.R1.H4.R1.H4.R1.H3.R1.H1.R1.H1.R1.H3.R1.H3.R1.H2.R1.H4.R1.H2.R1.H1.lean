import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s31342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 8855193845887406506012) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 98417029251104) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 70926084186193) (lf 8560027928508030550048) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1179782) (lf 954846693550620696) (lf 1179782) (lf 1179782)) (node (lf 62126769446959) (lf 9150620975343705309214) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810643) (lf 693631317556019208) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 8560280132286187012132) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845128286218) (lf 1117015862554853472) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16711622837) (lf 9298023798844391161900) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 9445669789237164769288) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808609) (lf 9445723866517553774662) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357631633) (lf 7896017195049270280216) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819325087) (lf 1080980472224153684) (lf 12819325087) (lf 12819325087)) (node (lf 62129454243881) (lf 1153035863212425296) (lf 62129454243881) (lf 62129454243881)) (lf 3244321))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 8855247889082935050268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 132505178546321) (lf 127555362455656) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248952497) (lf 9445579730438756728864) (lf 17248952497) (lf 17248952497))) (node (node (lf 114909770817677) (lf 109962438246440) (lf 114909770817677) (lf 114909770817677)) (node (lf 1080969475564863656) (lf 8855247895680004816936) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1567320846489067548) (lf 7305604282303086018568) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8389615675) (lf 8117459201921619902512) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361947) (lf 900805697581842456) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311931) (lf 123158724870190) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 990876589812842522) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 116061638510497148122693696) (lf 9445732885811436437596) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 123708011454609) (lf 1008916277895102488) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171361) (lf 9150548947436481200212) (lf 106115557171361) (lf 106115557171361)) (node (lf 132506789404873) (lf 8117288053041151606810) (lf 132506789404873) (lf 132506789404873)) (lf 3244337))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 59927477723173) (lf 9150593952646429409308) (lf 59927477723173) (lf 59927477723173)) (node (lf 761941) (lf 936836691409895456) (lf 761941) (lf 761941)) (node (lf 2056439) (lf 8560289137286418513952) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645553180676) (lf 864790094165835828) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 9002857885867424759972) (lf 1080973873006903336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418591) (lf 6936714436824497684488) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658288700) (lf 9445732861622180626480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224602) (lf 9297870665461944008728) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 95509714830349899919687724) (lf 1080973873812209716) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 128108474425509) (lf 891802895568650276) (lf 128108474425509) (lf 128108474425509)) (lf 9482770506746634698944)) (node (node (lf 88255274414894044227608610) (lf 9298167903037351002136) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14295834757) (lf 9372026976508780085344) (lf 14295834757) (lf 14295834757)) (node (lf 9150666052579047833768) (lf 8560081968405024210970) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277117))) (node (node (node (lf 110512261177481) (lf 3309953) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 8264898036627138740254) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 1062952878165819452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114389) (lf 8117414159328276348964) (lf 16712114389) (lf 16712114389))) (node (node (lf 2214797321) (lf 117661167124566) (lf 2214797321) (lf 2214797321)) (node (lf 1368215) (lf 8486529186987256873000) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 7674692286165279014920) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 8707854098070271393852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966841503) (lf 6641602569237720039448) (lf 14966841503) (lf 14966841503)) (node (lf 139100905971885) (lf 1080973874617516096) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273252903) (lf 936852085981970492) (lf 57731273252903) (lf 57731273252903)) (lf 3178773)) (node (node (lf 8412526040113556504708) (lf 7084261378811794538524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 1112473779482869768) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 8191291202118238208026) (lf 139104127590573) (lf 139104127590573)) (lf 3195211)))) (node (node (node (node (lf 286727) (lf 3211615) (lf 286727) (lf 286727)) (node (lf 89464347826477860678582308) (lf 6862963500321660567580) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465223) (lf 135801498337328) (lf 5436465223) (lf 5436465223)) (node (lf 70926084153393) (lf 7305703374689027883040) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10805715085) (lf 1035911486843437080) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126824) (lf 6641602578033813061672) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2056415) (lf 846753704886894600) (lf 2056415) (lf 2056415)) (node (lf 113643749955258445950943288) (lf 8707863092075386617892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 102815008792731) (lf 1117024658647875696) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 9150539918246993887276) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 9445723832432693313544) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023611969) (lf 9445777909713082318918) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677910169) (lf 8855247886883911794712) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260913) (lf 1026943873765376096) (lf 35738356260913) (lf 35738356260913)) (node (lf 66527500738601) (lf 1153042460282191964) (lf 66527500738601) (lf 66527500738601)) (lf 3522851))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 7822284264148849655836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131955422724240) (lf 129751768293484) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507057856689) (lf 8560181050895361425440) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 221203) (lf 1026913083681701928) (lf 221203) (lf 221203)) (node (lf 434227) (lf 9150422822457658785832) (lf 434227) (lf 434227)) (node (lf 16980386013) (lf 8559982879317617229832) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 9445624775231123537968) (lf 2072827) (lf 2072827))) (node (node (lf 51131384602653) (lf 8412417942723020161048) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064438813) (lf 1117015860944044078) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040483) (lf 738678309214519328) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002305) (lf 9445777922907221852254) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1335331) (lf 7896161310237346398232) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 8412724221582542372950) (lf 141300197695665) (lf 141300197695665)) (node (lf 136905372803301) (lf 9445453626350655242266) (lf 136905372803301) (lf 136905372803301)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 15906250925) (lf 8855464061865049227292) (lf 15906250925) (lf 15906250925)) (node (lf 134155184283858) (lf 1112510065246175268) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056371) (lf 9445777888822361391136) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 864793392700719162) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 466983) (lf 8855392010868080934952) (lf 466983) (lf 466983)) (node (lf 12913288357932668928030) (lf 8191093033839028895752) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 141304224719085) (lf 7674737350748855124028) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 6862945483724127797272) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 9298239976024551850036) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081112293) (lf 1044925282899525668) (lf 134706081112293) (lf 134706081112293)) (lf 3195139)) (node (node (lf 95119098552483) (lf 9150611964845915668504) (lf 95119098552483) (lf 95119098552483)) (node (lf 14228717700) (lf 8855473108646722584676) (lf 14228717700) (lf 14228717700)) (node (lf 1630370142566047842) (lf 7674692296060883664922) (lf 1630370142566047842) (lf 1630370142566047842)) (lf 3375425))) (node (node (node (lf 7379454313395251101828) (lf 131954818023491) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488437388) (lf 8264916051025648255006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120967255) (lf 936857586157355078) (lf 8120967255) (lf 8120967255)) (node (lf 16980549813) (lf 9445579732637779984420) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410057) (lf 136352864796792) (lf 3825410057) (lf 3825410057)) (node (lf 1515577) (lf 8855473075661373751336) (lf 1515577) (lf 1515577)) (node (lf 53332690051105) (lf 8707709954294892953608) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093889002893308837950) (lf 9445732868219250393148) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 35736342749213) (lf 8264916047727113371672) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 8412724209487914467392) (lf 4362592315) (lf 4362592315)) (node (lf 15638257891) (lf 1062952875548573756) (lf 15638257891) (lf 15638257891)) (lf 3326229)) (node (node (lf 6912532515) (lf 8855148809891132719132) (lf 6912532515) (lf 6912532515)) (node (lf 1035945575462789254) (lf 1112492471180820488) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 138554573168812) (lf 8707854079378573721626) (lf 138554573168812) (lf 138554573168812)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 9297933718055750565916) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271053890756686) (lf 114361222922320) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177961) (lf 8560081971703559094304) (lf 16175177961) (lf 16175177961))) (node (node (lf 11879456905) (lf 864776900026302492) (lf 11879456905) (lf 11879456905)) (node (lf 97318390276241) (lf 8412490009113151242280) (lf 97318390276241) (lf 97318390276241)) (node (lf 1126021967398977690) (lf 999876092217769992) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 1153058410315284712) (lf 7305757426680649449520) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550660251) (lf 1144050654458658936) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751533025091634) (lf 9298167914032467279916) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025113761) (lf 8707908112678497615880) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926889525345) (lf 8707854109065387671632) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88521223381137) (lf 8412553050711841521688) (lf 88521223381137) (lf 88521223381137)) (node (lf 70922862567457) (lf 1035953272043389028) (lf 70922862567457) (lf 70922862567457)) (node (lf 13282196222757368004648) (lf 1062977064804384872) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 1409186) (lf 9298023790048298139676) (lf 1409186) (lf 1409186)) (node (lf 1745107) (lf 806232304564568090) (lf 1745107) (lf 1745107)) (node (lf 141303419314385) (lf 8191291205416773091360) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5704491033) (lf 864785696119324716) (lf 5704491033) (lf 5704491033)) (node (lf 1532083) (lf 8855301938875533361192) (lf 1532083) (lf 1532083)) (node (lf 139103322218709) (lf 6936696422425988169736) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056379) (lf 8707800048277673082928) (lf 2056379) (lf 2056379))) (node (node (lf 103914386186381) (lf 9297861658262689251352) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311925) (lf 900822192135553076) (lf 68723839311925) (lf 68723839311925)) (node (lf 126459139874978) (lf 936836692819181600) (lf 126459139874978) (lf 126459139874978)) (lf 141304358904001)) (node (node (lf 15235063971) (lf 8265105198911463276568) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545776) (lf 9150621006130030886998) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835899561) (lf 8117306067439661121562) (lf 136904835899561) (lf 136904835899561)) (lf 3473719))) (node (node (node (lf 1188972292462395396) (lf 3391869) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12684992653) (lf 9150666010240467468316) (lf 12684992653) (lf 12684992653)) (node (lf 6376054807) (lf 1112492473865175088) (lf 6376054807) (lf 6376054807)) (node (lf 9224480056518695862450) (lf 7674638258362913259556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 109964048859200) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 8855401018067335692328) (lf 1515687) (lf 1515687)) (node (lf 140202833862871) (lf 7305703361494888349704) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224522429) (lf 8707755018878469062716) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805829787) (lf 7895963151853741735960) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021037) (lf 8412724206189379584058) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241445) (lf 891809492638416944) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 99517413531813) (lf 9150666008041444212760) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 9150666050922397696102) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 8707709964190497603610) (lf 68727060930661) (lf 68727060930661)) (lf 3522881))) (node (node (node (lf 774704907479523460) (lf 702645114417414168) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1360121175547961382) (lf 1080950779504082974) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6510256153) (lf 1112511167039520838) (lf 6510256153) (lf 6510256153)) (node (lf 991351) (lf 8560181053094384680996) (lf 991351) (lf 991351))) (node (node (lf 101165808427158) (lf 1135023663994601556) (lf 101165808427158) (lf 101165808427158)) (node (lf 4362543145) (lf 9372062974519473537064) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329681) (lf 8191246156226359771144) (lf 70925010329681) (lf 70925010329681)) (node (lf 17114587327) (lf 8117504250012521594950) (lf 17114587327) (lf 17114587327))) (node (node (lf 35736342732825) (lf 837753097467314200) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341807) (lf 9371954901322555981888) (lf 4228341807) (lf 4228341807)) (node (lf 15504007367) (lf 999907978323411014) (lf 15504007367) (lf 15504007367)) (lf 3244315)) (node (node (lf 15503515783) (lf 756690502392545308) (lf 15503515783) (lf 15503515783)) (node (lf 13490512009) (lf 1112503466297262088) (lf 13490512009) (lf 13490512009)) (node (lf 17047617766) (lf 9445732849527552720922) (lf 17047617766) (lf 17047617766)) (lf 3195219)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 900818891990007836) (lf 128105521160357) (lf 128105521160357)) (node (lf 1513271053890756686) (lf 120955675271260) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17248952553) (lf 7674692299359418548256) (lf 17248952553) (lf 17248952553))) (node (node (lf 14027202705) (lf 1008893187614048286) (lf 14027202705) (lf 14027202705)) (node (lf 106114751733905) (lf 810740295393460264) (lf 106114751733905) (lf 106114751733905)) (node (lf 68725987057693) (lf 5903651732698609958920) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315186360) (lf 8560136023695180660784) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214830107) (lf 702645107840745496) (lf 2214830107) (lf 2214830107)) (node (lf 9224227824150620029082) (lf 1008908577555300398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474209) (lf 792718206208180250) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926621089857) (lf 9445732879214366670928) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 123705863938193) (lf 8265006119719660945432) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268019740704) (lf 1117019164847833190) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835916005) (lf 6493974574551758274586) (lf 136904835916005) (lf 136904835916005)) (lf 3457327))) (node (node (node (lf 1122439) (lf 3539313) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1135017067730141212) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 891800691847618592) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 8191345248612301635616) (lf 2056437) (lf 2056437))) (node (node (lf 10182981046451145162756) (lf 1116987275252531244) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 4094074917) (lf 963880282695057448) (lf 4094074917) (lf 4094074917)) (node (lf 1135030266232471708) (lf 8191075019440519381000) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889492541) (lf 8707854091473201627184) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719763613) (lf 8264852997332330070040) (lf 121508719763613) (lf 121508719763613)) (node (lf 33538661785629) (lf 900825490670485556) (lf 33538661785629) (lf 33538661785629)) (node (lf 64328477483045) (lf 1062937482385784864) (lf 64328477483045) (lf 64328477483045)) (lf 141303419248833)) (node (node (lf 29140078370853) (lf 8412724187497681911832) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602263833815416992) (lf 8855473106447699329120) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789159081) (lf 7305703371390492999706) (lf 132506789159081) (lf 132506789159081)) (lf 3440955))) (node (node (node (lf 110511187370119) (lf 3408255) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577765) (lf 9372080982320913285148) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951430) (lf 1112511165563125808) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566517) (lf 8707655926492527198244) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429708439) (lf 1080969473349779520) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 8855446054063609479208) (lf 1466519) (lf 1466519)) (node (lf 14967038111) (lf 8560081958509419560968) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513900345131228) (lf 8560226102284798001212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671579287) (lf 8855193843688383250456) (lf 10671579287) (lf 10671579287)) (node (lf 106115557073053) (lf 9150620990736868098106) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547813) (lf 1044931879969292336) (lf 16443547813) (lf 16443547813)) (lf 3227913)) (node (node (lf 6641602578041397330052) (lf 9372062965723380514840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 9372081032898448162936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314358828) (lf 8560181047596826542106) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227975))) (node (node (node (lf 94568470126724) (lf 810731505474502680) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416622125) (lf 9150395795362336374814) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549291054145634328) (lf 1112511167710609488) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2040055) (lf 8191291207615796346916) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 1135024763506229334) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 8855247897879028072492) (lf 8120639513) (lf 8120639513)) (node (lf 8657838173) (lf 8117504215927661133832) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841393) (lf 9445669823322025230406) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10625756967207516225564) (lf 1143997876691910680) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 9298276011418640646208) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243941) (lf 990906276626792528) (lf 62129454243941) (lf 62129454243941)) (lf 3440927)) (node (node (lf 57727112241161) (lf 7895963154052764991516) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638077641) (lf 1044933528968298504) (lf 15638077641) (lf 15638077641)) (node (lf 1974385) (lf 7305649331493499338784) (lf 1974385) (lf 1974385)) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 9150341751067296202780) (lf 31339370061833) (lf 31339370061833)) (node (lf 876623) (lf 135800424595488) (lf 876623) (lf 876623)) (node (lf 70926084186161) (lf 8707601881097975398432) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1294480) (lf 963853892805378072) (lf 1294480) (lf 1294480)) (node (lf 35737416605737) (lf 9298194927933650157598) (lf 35737416605737) (lf 35737416605737)) (node (lf 2056413) (lf 720652915320291336) (lf 2056413) (lf 2056413)) (node (lf 8121131113) (lf 8707854084876131860516) (lf 8121131113) (lf 8121131113))) (node (node (lf 10404224881745549475850) (lf 1135030261064368224) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12953526441) (lf 1080973873275338796) (lf 12953526441) (lf 12953526441)) (node (lf 8657838161) (lf 8191345235418162102280) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808577) (lf 8560289158177139441734) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677910173) (lf 8264952076524132401176) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 1008923977697722454) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 999920072951316572) (lf 66527500754985) (lf 66527500754985)) (lf 3277089))) (node (node (node (lf 303109) (lf 3441003) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 9297969746852769595420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132506252353681) (lf 135805256433768) (lf 132506252353681) (lf 132506252353681)) (node (lf 16174948529) (lf 7674737335355692335136) (lf 16174948529) (lf 16174948529))) (node (node (lf 114910844559501) (lf 954855489643642920) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080961228892078224) (lf 9150395800859894513704) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1567320846287667228) (lf 7674539163777948139528) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8523833451) (lf 8191246178216592326704) (lf 8523833451) (lf 8523833451))) (node (node (lf 51131384569883) (lf 7822122132363240767512) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 136352864600110) (lf 33539064504365) (lf 33539064504365)) (node (lf 9445746397716005126304) (lf 999883789067599898) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304359002361) (lf 8707908158857985982556) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8265006124671624773784) (lf 1080973871933161496) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728441) (lf 8855446078252865290324) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404841) (lf 8191075029336124031002) (lf 132506789404841) (lf 132506789404841)) (lf 3260721))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 11879686309) (lf 9298167905236374257692) (lf 11879686309) (lf 11879686309)) (node (lf 958549) (lf 1153057305031344160) (lf 958549) (lf 958549)) (node (lf 2023635) (lf 8707863089876363362336) (lf 2023635) (lf 2023635))) (node (node (lf 2080579607) (lf 1008905282241953844) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675520925874) (lf 1117002670025932840) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825364353055) (lf 7305649318299359805448) (lf 69825364353055) (lf 69825364353055)) (node (lf 114852565098911132447113276) (lf 8707908134668730171440) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615939724) (lf 6346436649659320827928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919622172) (lf 8855401024664405458996) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15906676963) (lf 936838891842437156) (lf 15906676963) (lf 15906676963)) (lf 9482770504547611443392)) (node (node (lf 88255274378863047984037892) (lf 9371954879332323426328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576581) (lf 9298276029010826690656) (lf 15369576581) (lf 15369576581)) (node (lf 9150666052578913616040) (lf 8707655920994969059354) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309885))) (node (node (node (lf 110512261243017) (lf 1008889885857349643) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884133) (lf 8855193846986918133790) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272597) (lf 1112518862949941308) (lf 6510272597) (lf 6510272597)) (node (lf 16712114357) (lf 8191201135623248773156) (lf 16712114357) (lf 16712114357))) (node (node (lf 270361) (lf 123158725263456) (lf 270361) (lf 270361)) (node (lf 2023591) (lf 8855464068462118993960) (lf 2023591) (lf 2023591)) (node (lf 6510338141) (lf 8117414143935113560072) (lf 6510338141) (lf 6510338141)) (node (lf 9445872510601273245884) (lf 9445723861019995635772) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843104918) (lf 7084324427007554584600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905906333) (lf 1117002671636545600) (lf 139100905906333) (lf 139100905906333)) (node (lf 13208400238713586335782) (lf 990895281510514748) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3195157)) (node (node (lf 8412526040113757855876) (lf 7895918118056491204636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 126458200129735) (lf 1112477078017802248) (lf 126458200129735) (lf 126458200129735)) (node (lf 138554573168868) (lf 8560226083593100328986) (lf 138554573168868) (lf 138554573168868)) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 97318121824421) (lf 7084324429206577840156) (lf 97318121824421) (lf 97318121824421)) (node (lf 6376005711) (lf 135802303643708) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 7674638256163890004000) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 1080947483117223960) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678124) (lf 7084324435803647606824) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1826971) (lf 891789701160681480) (lf 1826971) (lf 1826971)) (node (lf 141303956283577) (lf 9445732855025110859812) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10671595675) (lf 1135039057157390448) (lf 10671595675) (lf 10671595675)) (node (lf 16711622825) (lf 9150548925446248644652) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212113) (lf 8560289124092278980616) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889590897) (lf 9445795924111591833670) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 106113677910161) (lf 9150395792063801491480) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356162593) (lf 1080987069293920352) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642281) (lf 1044957168736731230) (lf 66528037642281) (lf 66528037642281)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3260781) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 8265006121918684200988) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131956429430928) (lf 135805524869228) (lf 131956429430928) (lf 131956429430928)) (node (lf 141303419347153) (lf 8707755003485306273824) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 679955) (lf 1080956279210246184) (lf 679955) (lf 679955)) (node (lf 483379) (lf 900825489865179176) (lf 483379) (lf 483379)) (node (lf 15101304989) (lf 8707556831907562078216) (lf 15101304989) (lf 15101304989)) (node (lf 16980598971) (lf 8117504237917893689392) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241624093) (lf 8486204919017992585240) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860077) (lf 1135030259721961518) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913024035) (lf 792721504743063584) (lf 6913024035) (lf 6913024035)) (node (lf 141304358969585) (lf 9445795937305731367006) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10699552943005363372067) (lf 8265096191712208519192) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 141300197695649) (lf 8855446079352376918102) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789388489) (lf 6493992588950267789338) (lf 132506789388489) (lf 132506789388489)) (lf 3473717))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 9150611967044938924060) (lf 12684992677) (lf 12684992677)) (node (lf 1761367) (lf 1044933530847346724) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 9445795903220870905888) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 1008908580776837178) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123072213014) (lf 9150539916047970631720) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424395685918) (lf 8560027915313891016712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719069) (lf 8117459208518689669180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52229017165851) (lf 7084306412609045069848) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399665325) (lf 8265006138411358617658) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906709733) (lf 1062939681409040420) (lf 15906709733) (lf 15906709733)) (lf 3227907)) (node (node (lf 125905424130211) (lf 8855473066865280729112) (lf 125905424130211) (lf 125905424130211)) (node (lf 15302459524) (lf 9150621013826612281444) (lf 15302459524) (lf 15302459524)) (node (lf 1941613) (lf 8117414153830718210074) (lf 1941613) (lf 1941613)) (lf 3408193))) (node (node (node (lf 7379454317793297612932) (lf 1008923970718318603) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1360121175547961382) (lf 8855211861385427648542) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6510272537) (lf 1112503470458011718) (lf 6510272537) (lf 6510272537)) (node (lf 16443547861) (lf 7674737337554715590692) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954929289) (lf 963886878154211412) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543157) (lf 9150620980841263448104) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 9445579717244617195528) (lf 6510338129) (lf 6510338129)) (node (lf 17249067259) (lf 8707908141265799938108) (lf 17249067259) (lf 17249067259))) (node (node (lf 53328528793629) (lf 8855211858086892765208) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592303) (lf 8855446067257749012544) (lf 4362592303) (lf 4362592303)) (node (lf 128108608643271) (lf 1153024868096147516) (lf 128108608643271) (lf 128108608643271)) (lf 3277079)) (node (node (lf 6912598055) (lf 9150296715071022415900) (lf 6912598055) (lf 6912598055)) (node (lf 126458200121478) (lf 891811141637423112) (lf 126458200121478) (lf 126458200121478)) (node (lf 138554371768492) (lf 9445723842328297963546) (lf 138554371768492) (lf 138554371768492)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 101716705222821) (lf 864776894657445916) (lf 101716705222821) (lf 101716705222821)) (node (lf 184724396580942) (lf 135803645821008) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248952557) (lf 8707655924293503942688) (lf 17248952557) (lf 17248952557))) (node (node (lf 14026940553) (lf 1008892088102420508) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 8855211866882985787432) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810525) (lf 1044912088491556872) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 7674692308155511570480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 1144052853481914492) (lf 12550627475) (lf 12550627475)) (node (lf 12819341499) (lf 8855464070661142249516) (lf 12819341499) (lf 12819341499)) (node (lf 141302345490593) (lf 9445795890026731372552) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889525313) (lf 9445723872015111913552) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 106113677893785) (lf 8486340027006813945880) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 1080989268317175908) (lf 70922862469153) (lf 70922862469153)) (node (lf 13282196226605860044840) (lf 1153049057351958632) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3457321))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (node (lf 1523884) (lf 9371810766343270563868) (lf 1523884) (lf 1523884)) (node (lf 14295916691) (lf 720660610760835098) (lf 14295916691) (lf 14295916691)) (node (lf 9445818463007429755056) (lf 8560226086891635212320) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5704687641) (lf 109962706681900) (lf 5704687641) (lf 5704687641)) (node (lf 1466531) (lf 9150449844055423057960) (lf 1466531) (lf 1466531)) (node (lf 123709890928797) (lf 7305631303900850290696) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 9445669811227397324848) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 6198817661073102192664) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221912093) (lf 8264979113515059462196) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 990879888347725856) (lf 1876069) (lf 1876069)) (lf 141304224751809)) (node (node (lf 1368227) (lf 8412679151501408124952) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545760) (lf 9150666042126304673878) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108474212521) (lf 8560027925209495666714) (lf 128108474212521) (lf 128108474212521)) (lf 3506487))) (node (node (node (lf 9740061028098481635332) (lf 3416479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906349229) (lf 9298239962830412316700) (lf 15906349229) (lf 15906349229)) (node (lf 5839052823) (lf 1112497971423395888) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 8117360116132747804708) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 954868683783176256) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 9150548923247225389096) (lf 1515671) (lf 1515671)) (node (lf 123710025162911) (lf 7674638242969750470664) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 9445624781828193304636) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805829783) (lf 8264898033328603856920) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021021) (lf 8486511182484352008250) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 936845488912203824) (lf 16443613413) (lf 16443613413)) (lf 3383707)) (node (node (lf 95119098552453) (lf 9298239960631389061144) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504854511682) (lf 9298276037806919712880) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722662957) (lf 7674737332057157451802) (lf 62129722662957) (lf 62129722662957)) (lf 3547567))) (node (node (node (lf 85771571798148) (lf 756688309945958424) (lf 85771571798148) (lf 85771571798148)) (node (lf 166030416928806) (lf 6862999530218191224862) (lf 166030416928806) (lf 166030416928806)) (node (lf 8120868889) (lf 1112518863621029958) (lf 8120868889) (lf 8120868889)) (node (lf 1040503) (lf 8707755005684329529380) (lf 1040503) (lf 1040503))) (node (node (lf 101165338640520) (lf 1008923973939626070) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543129) (lf 9372080988917983051816) (lf 4362543129) (lf 4362543129)) (node (lf 53332689952801) (lf 8560181037701221892104) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099733975230) (lf 8191291226307494019142) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625612834976808796184) (lf 1008889885857529880) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341791) (lf 9150666030031676768320) (lf 4228341791) (lf 4228341791)) (node (lf 15503777959) (lf 1044943974597197894) (lf 15503777959) (lf 15503777959)) (lf 3277083)) (node (node (lf 1035920284480454790) (lf 6641584557038233780252) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 1112510063367127048) (lf 128107132035271) (lf 128107132035271)) (node (lf 1966310) (lf 8707908122574102265882) (lf 1966310) (lf 1966310)) (lf 3178841)))) (node (node (node (node (lf 89070240841860) (lf 3539303) (lf 89070240841860) (lf 89070240841860)) (node (lf 128104447385737) (lf 7896017197248293535772) (lf 128104447385737) (lf 128104447385737)) (node (lf 184725470445649) (lf 135804451127388) (lf 184725470445649) (lf 184725470445649)) (node (lf 16175145169) (lf 8191201133424225517600) (lf 16175145169) (lf 16175145169))) (node (node (lf 88520417976457) (lf 1080950781652107294) (lf 88520417976457) (lf 88520417976457)) (node (lf 132504104607913) (lf 1008898681950552104) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725718556701) (lf 6051225685288554807304) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 8707709976285125509168) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477275) (lf 6641530511643681980440) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 1116994970222805038) (lf 1548349) (lf 1548349)) (node (lf 141302345375905) (lf 846761401736724506) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926620958785) (lf 8707908152260916215888) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123708011454621) (lf 8855301930079440338968) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228420168508112928) (lf 1117024662405972080) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608659657) (lf 6936696432321592819738) (lf 128108608659657) (lf 128108608659657)) (lf 3522863))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350181) (lf 9298122869240100470812) (lf 33538393350181) (lf 33538393350181)) (node (lf 696403) (lf 891800695136108576) (lf 696403) (lf 696403)) (node (lf 2007267) (lf 8560280130087163756576) (lf 2007267) (lf 2007267))) (node (node (lf 10182981059645553180690) (lf 105562780467246) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 93091568025198314593337380) (lf 1008916278968844328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 8560009900915381501960) (lf 1826911) (lf 1826911)) (node (lf 70926889361469) (lf 9445723854422925869104) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730829) (lf 8412426949922274918424) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 8265006135112823734324) (lf 68723570810925) (lf 68723570810925)) (node (lf 13134604255219359170596) (lf 1153009474933358624) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 9482770506747171700960)) (node (node (lf 55528894308389) (lf 8486511163792654336024) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 9298194964217533874272) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 7674638252865355120666) (lf 136904835670185) (lf 136904835670185)) (lf 3522875))) (node (node (node (lf 110511187370117) (lf 3473791) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 756691601904173086) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951382) (lf 1112497972228702268) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 9445525689442251440164) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642887) (lf 1116998270368809024) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 9150593959243499175976) (lf 1564839) (lf 1564839)) (node (lf 17114587295) (lf 8707655911099364409352) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345131196) (lf 8707800054874742849596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12819095707) (lf 9150341748868272947224) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472877) (lf 963880284305670208) (lf 139101174472877) (lf 139101174472877)) (node (lf 9003074085041039229092) (lf 1062946278478807088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260681)) (node (node (lf 8412526040113757855906) (lf 9372080980121890029592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 98415687041032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 8707755000186771390490) (lf 139104396091621) (lf 139104396091621)) (lf 3260743))) (node (node (node (lf 10671497351) (lf 837753103238774808) (lf 10671497351) (lf 10671497351)) (node (lf 62125695688749) (lf 9297969747952281223198) (lf 62125695688749) (lf 62125695688749)) (node (lf 1549304248956272664) (lf 1112518864292118608) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2089207) (lf 8560226089090658467876) (lf 2089207) (lf 2089207))) (node (node (lf 32437673631771) (lf 1144031962760986710) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 9297969755648862617644) (lf 12953526453) (lf 12953526453)) (node (lf 6510321697) (lf 8191291192222633558024) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841377) (lf 8191345269503022563398) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10625756967207516225560) (lf 6862999526919656341528) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 9372062987713613070400) (lf 12953575611) (lf 12953575611)) (node (lf 66527500755045) (lf 999913475881549904) (lf 66527500755045) (lf 66527500755045)) (lf 3490079)) (node (node (lf 26940786647049) (lf 8264898035527627112476) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399305) (lf 1112516660436992008) (lf 14027399305) (lf 14027399305)) (node (lf 70926084186217) (lf 7674584212968361459744) (lf 70926084186217) (lf 70926084186217)) (lf 3178845))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 9297915703657241051164) (lf 57727649128457) (lf 57727649128457)) (node (lf 647179) (lf 98417297686564) (lf 647179) (lf 647179)) (node (lf 62129722499121) (lf 9445471644047699640352) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1294470) (lf 1008889889079164952) (lf 1294470) (lf 1294470)) (node (lf 62126769446957) (lf 9150666011339979096094) (lf 62126769446957) (lf 62126769446957)) (node (lf 1810587) (lf 738667313829806088) (lf 1810587) (lf 1810587)) (node (lf 8658034793) (lf 9445723847825856102436) (lf 8658034793) (lf 8658034793))) (node (node (lf 10404224882845061103626) (lf 1080989264559079524) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526425) (lf 1117002670294368300) (lf 12953526425) (lf 12953526425)) (node (lf 6510223393) (lf 8560280116893024223240) (lf 6510223393) (lf 6510223393)) (node (lf 70927023743073) (lf 8707863110767084290118) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 123705863954589) (lf 8412526029114077249560) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325151) (lf 1080981571735781462) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642341) (lf 1044956069225103452) (lf 66528037642341) (lf 66528037642341)) (lf 3293473))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 9297996768450533867548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131956429430984) (lf 129751768203315) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419347177) (lf 8117459193125526880288) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7674638256168252833928) (lf 963862688898400296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080969475564863632) (lf 8264979106917989695528) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12839492374438441811996) (lf 8117261021547782684680) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523833403) (lf 8560181059691454447664) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093911069) (lf 7895909108658213191704) (lf 4093911069) (lf 4093911069)) (node (lf 33539064504349) (lf 1035951066443415598) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564843680) (lf 1044919785341386778) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304359002353) (lf 9445777921807710224476) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8265006124671624741008) (lf 1117002668952191000) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197728417) (lf 9150593983432754987092) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835915945) (lf 8560009910810986151962) (lf 136904835915945) (lf 136904835915945)) (lf 3309873))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 12685025453) (lf 9371954881531346681884) (lf 12685025453) (lf 12685025453)) (node (lf 14832804051) (lf 1112497970618089508) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 9445732852826087604256) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 1080962876280012852) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319140) (lf 7896161319033439420456) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913288357932668993614) (lf 7674584199774221926408) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 141304224768237) (lf 9445777897618454413360) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 990895282651873420) (lf 756688303369289752) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95509714830349899516968988) (lf 9298167918430513791028) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307497681061) (lf 990882087370981412) (lf 130307497681061) (lf 130307497681061)) (lf 9482761497348356702400)) (node (node (lf 88255274414894044026257412) (lf 8486529178191163850776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369674885) (lf 9372063005305799114848) (lf 15369674885) (lf 15369674885)) (node (lf 7315742819) (lf 9445525683944693301274) (lf 7315742819) (lf 7315742819)) (lf 3326269))) (node (node (node (lf 6198790635083801870468) (lf 1008889885857701912) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739076749) (lf 9150341752166807830558) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885333) (lf 1153024870713393212) (lf 8120885333) (lf 8120885333)) (node (lf 16980549861) (lf 8560136017098110894116) (lf 16980549861) (lf 16980549861))) (node (node (lf 204809) (lf 126457260146790) (lf 204809) (lf 204809)) (node (lf 2023575) (lf 9150611973642008690728) (lf 2023575) (lf 2023575)) (node (lf 53332690051153) (lf 8191201120230085984264) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 8560289152679581302844) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 7822194189957278826520) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 1135017070146060352) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13208400238713586106406) (lf 999902480765272124) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3227925)) (node (node (lf 3154452519) (lf 8264852999531353325596) (lf 3154452519) (lf 3154452519)) (node (lf 117661167575174) (lf 1112479277041090568) (lf 117661167575174) (lf 117661167575174)) (node (lf 1135039063399366828) (lf 8707800036183045177370) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 8264916049926136627228) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 108863664783430) (lf 6375989319) (lf 6375989319)) (node (lf 70926083956785) (lf 8117360113933724549152) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14026940557) (lf 1116976280136253464) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333661736) (lf 900814494748737576) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1728667) (lf 936825697434468360) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 8707908128071660404772) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550643867) (lf 1144046256412147824) (lf 12550643867) (lf 12550643867)) (node (lf 16711622809) (lf 8855446056262632734764) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 8707863076682223829000) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 8191345275000580702288) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123705863954577) (lf 7896044216647034552344) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221944865) (lf 1117015866312949856) (lf 35738221944865) (lf 35738221944865)) (node (lf 13282196226605860044900) (lf 1062971567246245982) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227941))) (node (node (node (lf 1155205) (lf 3309933) (lf 1155205) (lf 1155205)) (node (lf 12550774947) (lf 8855301932278463594524) (lf 12550774947) (lf 12550774947)) (node (lf 12470386349580669698066) (lf 140754065391744) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 141303419347121) (lf 9445624766435030515744) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 945853788618670227) (lf 1116985076229275688) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417827) (lf 7822284270745919422504) (lf 417827) (lf 417827)) (node (lf 16980353237) (lf 6051252706886319079432) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 8191291214212866113584) (lf 2089211) (lf 2089211))) (node (node (lf 88521223397517) (lf 8855139800492854706200) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860061) (lf 1035953265466703918) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 846764700271607840) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969537) (lf 9445795942803289505896) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11208532131) (lf 8855392002071987912728) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 9150593984532266614870) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506789388457) (lf 6936714446720102334490) (lf 132506789388457) (lf 132506789388457)) (lf 3359031))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611185293) (lf 9150620974244193681436) (lf 11611185293) (lf 11611185293)) (node (lf 5839151175) (lf 1112516662316040228) (lf 5839151175) (lf 5839151175)) (node (lf 1859763) (lf 6936768495413189017636) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 1080966174814896186) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 9298113868637915480104) (lf 1515699) (lf 1515699)) (node (lf 17114603743) (lf 8707601867903835865096) (lf 17114603743) (lf 17114603743)) (node (lf 141304224653533) (lf 8191246184813662093372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960966121102983190) (lf 900812294651707416) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 139100906021045) (lf 1008916280176803898) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132901) (lf 1153011673956614180) (lf 130307766132901) (lf 130307766132901)) (lf 3260675)) (node (node (lf 125905692565667) (lf 9150620972045170425880) (lf 125905692565667) (lf 125905692565667)) (node (lf 125358554284164) (lf 9150666049822886068324) (lf 125358554284164) (lf 125358554284164)) (node (lf 62129722712165) (lf 8191201130125690634266) (lf 62129722712165) (lf 62129722712165)) (lf 3440961))) (node (node (node (lf 221195) (lf 1080987063388209163) (lf 221195) (lf 221195)) (node (lf 166029477404710) (lf 9371720695450234617886) (lf 166029477404710) (lf 166029477404710)) (node (lf 8120885273) (lf 1112510067527876678) (lf 8120885273) (lf 8120885273)) (node (lf 16443547829) (lf 8117459195324550135844) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715631349897) (lf 1008922874427998292) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639465) (lf 9150666016837537234984) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 7674737322161552801800) (lf 8657838175) (lf 8657838175)) (node (lf 17249067231) (lf 9445777904215524180028) (lf 17249067231) (lf 17249067231))) (node (node (lf 53328528793625) (lf 9150359763266782461976) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 9150593972437638709312) (lf 4362592287) (lf 4362592287)) (node (lf 15638257863) (lf 936857583540109382) (lf 15638257863) (lf 15638257863)) (lf 3162395)) (node (node (lf 15503532199) (lf 9297870667660967264284) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 1112497968739041288) (lf 14027399367) (lf 14027399367)) (node (lf 17114734823) (lf 8560289133987883630618) (lf 17114734823) (lf 17114734823)) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 1080949679992455196) (lf 128104984289445) (lf 128104984289445)) (node (lf 184725470322766) (lf 120955675050035) (lf 184725470322766) (lf 184725470322766)) (node (lf 16175177937) (lf 9445525687243228184608) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879587985) (lf 1080949682140479516) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 9297933724652820332584) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725987057749) (lf 1062926487001071624) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 8117414165925346115632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 837756402579759250) (lf 5829873772398985314328) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107355) (lf 9298239971626505338924) (lf 12685107355) (lf 12685107355)) (node (lf 141302345474257) (lf 720660612170121242) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889394241) (lf 8560289163674697580624) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123705863938201) (lf 9150422813661565763608) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288241712) (lf 1117018065336205412) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196226605860028456) (lf 1153051256375214188) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 12483657890) (lf 1008916278163537948) (lf 12483657890) (lf 12483657890)) (node (lf 1761491) (lf 1112477079225761818) (lf 1761491) (lf 1761491)) (node (lf 1007715) (lf 8707800039481580060704) (lf 1007715) (lf 1007715))) (node (node (lf 5704687645) (lf 963864887921655852) (lf 5704687645) (lf 5704687645)) (node (lf 1466515) (lf 9298023796645367906344) (lf 1466515) (lf 1466515)) (node (lf 139103322218653) (lf 7674566185375712411656) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019293) (lf 8191345257408394657840) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914654638221) (lf 6641539518842936737816) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 9150422829054728552500) (lf 68723839311917) (lf 68723839311917)) (node (lf 57731139264549) (lf 999887087602483232) (lf 57731139264549) (lf 57731139264549)) (lf 141304224686273)) (node (node (lf 1859747) (lf 8855401009271242670104) (lf 1859747) (lf 1859747)) (node (lf 9445602264933595480224) (lf 9298239994716249522262) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136905372803273) (lf 8707601877799440515098) (lf 136905372803273) (lf 136905372803273)) (lf 3522871))) (node (node (node (lf 1188972293469052934) (lf 3539325) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15906218125) (lf 9298275991627431346204) (lf 15906218125) (lf 15906218125)) (node (lf 122609976631495) (lf 1112503468981616688) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 8191147092427720228900) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642899) (lf 963875883037933632) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 8412724196293774934056) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 8117360100739585015816) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527037) (lf 8117504244514963456060) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12819112095) (lf 8412471985918548705304) (lf 12819112095) (lf 12819112095)) (node (lf 106115557138605) (lf 9298167921729048674362) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081079461) (lf 990888684440748080) (lf 134706081079461) (lf 134706081079461)) (lf 3178761)) (node (node (lf 125905692598437) (lf 9372026936926361485336) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664488512300269574) (lf 9372063014101892137072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429734148749317144620) (lf 8117459189826991996954) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162439))) (node (node (node (lf 94567664820356) (lf 774702708455473176) (lf 94567664820356) (lf 94567664820356)) (node (lf 1450033) (lf 8264952079822667284510) (lf 1450033) (lf 1450033)) (node (lf 8120967193) (lf 1112510068198965328) (lf 8120967193) (lf 8120967193)) (node (lf 974951) (lf 9445624768634053771300) (lf 974951) (lf 974951))) (node (node (lf 828750302635278472) (lf 1080981567977685078) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 1008900880973807660) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329633) (lf 8707754990291166740488) (lf 70925010329633) (lf 70925010329633)) (node (lf 2105473) (lf 8560226107782356140102) (lf 2105473) (lf 2105473))) (node (node (lf 10625756950164884652056) (lf 1116976278525034520) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 9298239982621621616704) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 1062958373106712646) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293467)) (node (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 999897532694511624) (lf 114912455614601) (lf 114912455614601)) (node (lf 2081008) (lf 6493992592248802672672) (lf 2081008) (lf 2081008)) (lf 3211609)))) (node (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 128105521225897) (lf 8264952078723155656732) (lf 128105521225897) (lf 128105521225897)) (node (lf 132506252353737) (lf 122057804316766) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145137) (lf 8560136014899087638560) (lf 16175145137) (lf 16175145137))) (node (node (lf 114908697043081) (lf 92368640786472) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030800529) (lf 900818892795314216) (lf 132503030800529) (lf 132503030800529)) (node (lf 1567320846489067604) (lf 6493947543058389352456) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 8523849851) (lf 9445579739234849751088) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521691) (lf 6862891440528599253016) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026805) (lf 1008911876090232878) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942032) (lf 891797398010511386) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926084087873) (lf 9445795929609149972560) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 106113677861009) (lf 954873082366558232) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421857) (lf 1135039060915486832) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608659625) (lf 7305631313796454940698) (lf 128108608659625) (lf 128108608659625)) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3424627) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 8486511165991677591580) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241820755) (lf 1112497970349654048) (lf 6241820755) (lf 6241820755)) (node (lf 2007251) (lf 8707854082677108604960) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645284696068) (lf 131951059927086) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 134702591025317) (lf 1026930677478359080) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690001999) (lf 8707583853505326350344) (lf 53332690001999) (lf 53332690001999)) (node (lf 68727329366109) (lf 8560289146082511536176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 846764701413228684) (lf 8486213926217247342616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570810909) (lf 9298023803242437673012) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132963) (lf 792723703766319140) (lf 130307766132963) (lf 130307766132963)) (lf 9482770506747171700928)) (node (node (lf 55528894341157) (lf 8855446045267516456984) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 9150666047623862812768) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 8117360110635189665818) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178813))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812916909) (lf 7084306415907579953182) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108003719927611542) (lf 936852088599216188) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980582645) (lf 7305757420083579682852) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 1135012668878323776) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 9298167911833444024360) (lf 1564823) (lf 1564823)) (node (lf 140202699579551) (lf 9445525674049088651272) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345000124) (lf 9445669817824467091516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14966579355) (lf 9297915701458217795608) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472861) (lf 1008916280579457088) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 1153018271026380848) (lf 1892455) (lf 1892455)) (lf 3293449)) (node (node (lf 8412490009117514285188) (lf 6641539521041959993372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 135799082385416) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 9445624763136495632410) (lf 132507057823917) (lf 132507057823917)) (lf 3293511))) (node (node (node (lf 10604380294) (lf 864774701003046936) (lf 10604380294) (lf 10604380294)) (node (lf 35737416622121) (lf 8855301933377975222302) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956256280) (lf 1112516666074136668) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2023655) (lf 8707800041680603316260) (lf 2023655) (lf 2023655))) (node (node (lf 85231410240267290920763402) (lf 1026943870007279712) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 8265006130714777223212) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 8560226073697495678984) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 8560280150977884684358) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625756967207516209176) (lf 7084360455804573614104) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575583) (lf 9372081002112122585152) (lf 12953575583) (lf 12953575583)) (node (lf 57731273498665) (lf 1044949472155336784) (lf 57731273498665) (lf 57731273498665)) (lf 3178785)) (node (node (lf 57727649128485) (lf 8412471988117571960860) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012041) (lf 1112518859460280328) (lf 15638012041) (lf 15638012041)) (node (lf 62129722695761) (lf 8117306070738196004896) (lf 62129722695761) (lf 62129722695761)) (lf 3195229))))) (node (node (node (node (node (lf 155655) (lf 3162463) (lf 155655) (lf 155655)) (node (lf 57728185999369) (lf 6641602571436743295004) (lf 57728185999369) (lf 57728185999369)) (node (lf 1486246156383567882) (lf 135800693030948) (lf 1486246156383567882) (lf 1486246156383567882)) (node (lf 70926084153425) (lf 6936768493214165762080) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9731940489) (lf 1026904287588679704) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 774711497971826728) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827027) (lf 792710509358350344) (lf 1827027) (lf 1827027)) (node (lf 8121032761) (lf 8560289139485441769508) (lf 8121032761) (lf 8121032761))) (node (node (lf 87421711769747) (lf 1080990364070707302) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 7896161321232462676012) (lf 16711688377) (lf 16711688377)) (node (lf 8657838113) (lf 8707854069482969071624) (lf 8657838113) (lf 8657838113)) (node (lf 70927023743041) (lf 8707908146763358076998) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88521357598865) (lf 8486313005409049673752) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581121) (lf 1117010368754810966) (lf 1581121) (lf 1581121)) (node (lf 62129454227497) (lf 1062970467734618204) (lf 62129454227497) (lf 62129454227497)) (lf 3326241))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 900825489059872796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 123159329702032) (lf 129754385711212) (lf 123159329702032) (lf 123159329702032)) (node (lf 132507057856721) (lf 8191246169420499304480) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 1008898685172187176) (lf 1204243) (lf 1204243)) (node (lf 1080969475564830864) (lf 8855274917277769089064) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101305045) (lf 8191047997842755108872) (lf 15101305045) (lf 15101305045)) (node (lf 17114833147) (lf 8707755012281399296048) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241394717) (lf 8264843990133075312664) (lf 6241394717) (lf 6241394717)) (node (lf 68723570860085) (lf 1080987063388209198) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214430625952) (lf 1062934183850901530) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304359002337) (lf 8707908159957497610334) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8265006124671490523280) (lf 1135017067461705752) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288670369) (lf 9150666041026793046100) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608430249) (lf 8707583863400931000346) (lf 128108608430249) (lf 128108608430249)) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 11879686285) (lf 8486529180390187106332) (lf 11879686285) (lf 11879686285)) (node (lf 16443482325) (lf 990890335318802468) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 8707908125872637149216) (lf 2056403) (lf 2056403))) (node (node (lf 5838725143) (lf 1135006071808557108) (lf 5838725143) (lf 5838725143)) (node (lf 1098981675319574692) (lf 8265096200508301541416) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12913153249393488019486) (lf 8117306057544056471560) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 139105067180253) (lf 9445795912016963928112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990895282853224588) (lf 6641584554839210524696) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557187757) (lf 9150620987438333214772) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789605) (lf 999889286625738788) (lf 15369789605) (lf 15369789605)) (lf 3162371)) (node (node (lf 88255274414894044227608580) (lf 8855464059666025971736) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15302557896) (lf 9372081019704308629600) (lf 15302557896) (lf 15302557896)) (node (lf 8255283307) (lf 7305757414586021543962) (lf 8255283307) (lf 8255283307)) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 131954818023435) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812884109) (lf 7084324430306089467934) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167513) (lf 1153057306910392380) (lf 5839167513) (lf 5839167513)) (node (lf 16980549845) (lf 8707709969688055742500) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214797321) (lf 131954818285680) (lf 2214797321) (lf 2214797321)) (node (lf 9076653869361316282518) (lf 9298185926231953539112) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329693) (lf 8560136001704948105224) (lf 70925010329693) (lf 70925010329693)) (node (lf 14093889002893577470014) (lf 8707863105269526151228) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 18144022470681) (lf 7895981166252251250712) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 8265105220901695832128) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13208400238163494748198) (lf 1044938477039059004) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277077)) (node (node (lf 6912548903) (lf 8412426952121298173980) (lf 6912548903) (lf 6912548903)) (node (lf 126457260597382) (lf 1112485874110955528) (lf 126457260597382) (lf 126457260597382)) (node (lf 131957302001836) (lf 9445669799132769419290) (lf 131957302001836) (lf 131957302001836)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 8855211860285916020764) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 135802974732358) (lf 1712209) (lf 1712209)) (node (lf 13577380161131920359472) (lf 8191147090228696973344) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10805715081) (lf 1134990678645768216) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766697) (lf 8264916056523206393896) (lf 106114751766697) (lf 106114751766697)) (node (lf 2056347) (lf 990868892963012616) (lf 2056347) (lf 2056347)) (node (lf 141303956185273) (lf 9445777891021384646692) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815008776339) (lf 1135043455203901560) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 141302345490641) (lf 9445732839631948070920) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889590849) (lf 8560280156475442823248) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123708011454623) (lf 8264979098121896673304) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567473) (lf 1135030264822464608) (lf 70922862567473) (lf 70922862567473)) (node (lf 13282160193960349040680) (lf 1153043559793819742) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3342701) (lf 1351813) (lf 1351813)) (node (lf 12483657890) (lf 9150449837458353291292) (lf 12483657890) (lf 12483657890)) (node (lf 14430150867) (lf 720660606197432346) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 8117504229121800667168) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3557007385) (lf 810742500590780460) (lf 3557007385) (lf 3557007385)) (node (lf 1482931) (lf 8265006128515753967656) (lf 1482931) (lf 1482931)) (node (lf 14832803997) (lf 6493974564656153624584) (lf 14832803997) (lf 14832803997)) (node (lf 17114816699) (lf 8560226095687728234544) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914654638235) (lf 9150287705672744402968) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977629) (lf 1135033558256893998) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504007331) (lf 891800696545394720) (lf 15504007331) (lf 15504007331)) (lf 141304358904033)) (node (node (lf 1351843) (lf 9150539907251877609496) (lf 1351843) (lf 1351843)) (node (lf 7121298999747529801888) (lf 8855464093750886432854) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835899593) (lf 7305649328194964455450) (lf 136904835899593) (lf 136904835899593)) (lf 3424567))) (node (node (node (lf 1188963496369373188) (lf 3375485) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15906218149) (lf 9298194926834138529820) (lf 15906218149) (lf 15906218149)) (node (lf 6376054855) (lf 846775148047990832) (lf 6376054855) (lf 6376054855)) (node (lf 1728691) (lf 7305703376888051138596) (lf 1728691) (lf 1728691))) (node (node (lf 10268893319) (lf 1135009370343440442) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 8265105207707556298792) (lf 1564857) (lf 1564857)) (node (lf 15101321375) (lf 6936768480020026228744) (lf 15101321375) (lf 15101321375)) (node (lf 141304224653501) (lf 8560181066288524214332) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614550798358) (lf 7822176175558769311768) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103916399599773) (lf 1117002671233892410) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443580645) (lf 846773496364630064) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 125906229436579) (lf 9298194924635115274264) (lf 125906229436579) (lf 125906229436579)) (node (lf 15302557828) (lf 9298240002412830916708) (lf 15302557828) (lf 15302557828)) (node (lf 68726792478821) (lf 8560136011600552755226) (lf 68726792478821) (lf 68726792478821)) (lf 3473729))) (node (node (node (lf 95118293082253) (lf 1080987063388209219) (lf 95118293082253) (lf 95118293082253)) (node (lf 166030416937007) (lf 864777994169073694) (lf 166030416937007) (lf 166030416937007)) (node (lf 8120967253) (lf 999907980940656710) (lf 8120967253) (lf 8120967253)) (node (lf 16443416757) (lf 8191246171619522560036) (lf 16443416757) (lf 16443416757))) (node (node (lf 87971199107208) (lf 1117009265485086804) (lf 87971199107208) (lf 87971199107208)) (node (lf 8120639541) (lf 9298239969427482083368) (lf 8120639541) (lf 8120639541)) (node (lf 6510338081) (lf 8117459179931387346952) (lf 6510338081) (lf 6510338081)) (node (lf 17249067199) (lf 9445795918614033694780) (lf 17249067199) (lf 17249067199))) (node (node (lf 53330676293663) (lf 9297933715856727310360) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 9298167925027583557696) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 990900779068653638) (lf 15638257831) (lf 15638257831)) (lf 3195163)) (node (node (lf 15503515811) (lf 6346436651858344083484) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 936847137911209992) (lf 15638012103) (lf 15638012103)) (node (lf 17047617766) (lf 8707863086577828479002) (lf 17047617766) (lf 17047617766)) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 6862999529118679597084) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756686) (lf 120958292688988) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177905) (lf 7305757417884556427296) (lf 16175177905) (lf 16175177905))) (node (node (lf 14027071633) (lf 1134992877669023772) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 9371720700947792756776) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332555767837) (lf 1152998479548645384) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 8191201142220318539824) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286173) (lf 6198808653873847435288) (lf 1286173) (lf 1286173)) (node (lf 16845873339) (lf 1035926877187244078) (lf 16845873339) (lf 16845873339)) (node (lf 123709890896033) (lf 738675010679635994) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926621089889) (lf 8707863116264642429008) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 106113677893777) (lf 9297996766251510611992) (lf 106113677893777) (lf 106113677893777)) (node (lf 96718788228421268288241696) (lf 1080990367828803686) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404901) (lf 6051252716781923729434) (lf 132506789404901) (lf 132506789404901)) (lf 3440943))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 1523874) (lf 1080973872201596956) (lf 1523874) (lf 1523874)) (node (lf 14430134419) (lf 1112485875318915098) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 9445669802431304302624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836931263069306884) (lf 1008900884195442732) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1482805) (lf 9371810772940340330536) (lf 1482805) (lf 1482805)) (node (lf 139103053717661) (lf 8117288043145546956808) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 8560280138883256778800) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 6862900447727854010392) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311901) (lf 9297996781644673400884) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930430971941) (lf 1044923083876270112) (lf 59930430971941) (lf 59930430971941)) (lf 141303956250817)) (node (node (lf 1351717) (lf 9150548914451132366872) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 8855464099248444571744) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136905372803241) (lf 6936768489915630878746) (lf 136905372803241) (lf 136905372803241)) (lf 3391803))) (node (node (node (lf 1188972293469052932) (lf 3383707) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318390243469) (lf 9372062967922403770396) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 1112510066051481648) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 8560081973902582349860) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 1008911879311720512) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 8486511172588747358248) (lf 1466535) (lf 1466535)) (node (lf 17114587351) (lf 8191147077034557440008) (lf 17114587351) (lf 17114587351)) (node (lf 139104127525053) (lf 8191291220809935880252) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14966595743) (lf 8486258962213521129496) (lf 14966595743) (lf 14966595743)) (node (lf 139101174472885) (lf 9150611983537613340730) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676901) (lf 999895883695505456) (lf 15906676901) (lf 15906676901)) (lf 3211529)) (node (node (lf 125906229469349) (lf 9298275989428408090648) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736546106338197510) (lf 9372081028500401651824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314407980) (lf 8191246166121964421146) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211591))) (node (node (node (lf 94568470151309) (lf 83572547764248) (lf 94568470151309) (lf 94568470151309)) (node (lf 26941189365801) (lf 8412526032412612132894) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549304248956272724) (lf 999913478498795600) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 974935) (lf 8117504231320823922724) (lf 974935) (lf 974935))) (node (node (lf 101165808427144) (lf 1117010364996714582) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120639529) (lf 7084360466799689891884) (lf 8120639529) (lf 8120639529)) (node (lf 6510321745) (lf 9445624753240890982408) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841401) (lf 8707800060372300988486) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 87046201075363972919820312) (lf 1134990677302951960) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228243487) (lf 9372026958916594040896) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 1153030365654286406) (lf 1908841) (lf 1908841)) (lf 3326235)) (node (node (lf 26940786663433) (lf 7822176177757792567324) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 1112511162878771208) (lf 128106595147913) (lf 128106595147913)) (node (lf 2080998) (lf 6936714450018637217824) (lf 2080998) (lf 2080998)) (lf 3227993)))) (node (node (node (node (lf 73733) (lf 3228009) (lf 73733) (lf 73733)) (node (lf 128105521160329) (lf 8486313007608072929308) (lf 128105521160329) (lf 128105521160329)) (node (lf 123709085524113) (lf 135804585345118) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952529) (lf 8707709967489032486944) (lf 17248952529) (lf 17248952529))) (node (node (lf 97317584773261) (lf 864783497096069160) (lf 97317584773261) (lf 97317584773261)) (node (lf 132504104607889) (lf 8486313014205142695976) (lf 132504104607889) (lf 132504104607889)) (node (lf 1567305453124878364) (lf 6936669400828223897608) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 8389615723) (lf 7674737344151785357360) (lf 8389615723) (lf 8389615723))) (node (node (lf 4093878299) (lf 7084252369413516525592) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026781) (lf 117661166649390) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714698912) (lf 936833394284298266) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 116061638510497148659695712) (lf 8707863122861712195676) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 123705863905425) (lf 963880281621315608) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744817) (lf 8265105231896812109908) (lf 141300197744817) (lf 141300197744817)) (node (lf 136905372803303) (lf 7674566195271317061658) (lf 136905372803303) (lf 136905372803303)) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3473779) (lf 13355786375) (lf 13355786375)) (node (lf 59927477755949) (lf 8855446047466539712540) (lf 59927477755949) (lf 59927477755949)) (node (lf 7852499029) (lf 936836688792412192) (lf 7852499029) (lf 7852499029)) (node (lf 2007219) (lf 9445723845626832846880) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645553131524) (lf 837768496401563700) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 846777897163571364) (lf 1035937876733116456) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825498701903) (lf 9445453616455050592264) (lf 69825498701903) (lf 69825498701903)) (node (lf 68726792364093) (lf 8707863098672456384560) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084556) (lf 9150296712871999160344) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570745373) (lf 1008916279774150708) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241507) (lf 846766899294863396) (lf 15638241507) (lf 15638241507)) (lf 9482770506747171569856)) (node (node (lf 88253503491431971867082756) (lf 9150593950447406153752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369674953) (lf 9298240000213807661152) (lf 15369674953) (lf 15369674953)) (node (lf 8855486620552901755048) (lf 8191147086930162090010) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195197))) (node (node (node (lf 110511187435657) (lf 3211649) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 900812295054360606) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553853078) (lf 1112503469786923068) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114405) (lf 7674692301558441803812) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910025) (lf 1144019868133081152) (lf 1677910025) (lf 1677910025)) (node (lf 2023615) (lf 9371954888128416448552) (lf 2023615) (lf 2023615)) (node (lf 1144037465621446814) (lf 7305757404690416893960) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513899808129212) (lf 8191345264005464424508) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14966579351) (lf 9371702677753190219800) (lf 14966579351) (lf 14966579351)) (node (lf 103915996946589) (lf 1035937878343729216) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731273482311) (lf 891816089708183612) (lf 57731273482311) (lf 57731273482311)) (lf 3326217)) (node (node (lf 8412526037914533249156) (lf 6862900449926877265948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007083520135) (lf 806229004821676040) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091565) (lf 8117504225823265783834) (lf 139104396091565) (lf 139104396091565)) (lf 3342663))) (node (node (node (lf 10604380294) (lf 109961364504600) (lf 10604380294) (lf 10604380294)) (node (lf 62125695688745) (lf 8486511167091189219358) (lf 62125695688745) (lf 62125695688745)) (node (lf 1827037) (lf 1112516666208354398) (lf 1827037) (lf 1827037)) (node (lf 2023639) (lf 8191345250811324891172) (lf 2023639) (lf 2023639))) (node (node (lf 10404098780955983101962) (lf 1080987065535823968) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416622745) (lf 8855301941074556616748) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 8707800026287440527368) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808625) (lf 8707854103567829532742) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 88521357631641) (lf 900818891721572376) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114341567) (lf 1008922878186094676) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642343) (lf 1062963870664851536) (lf 66528037642343) (lf 66528037642343)) (lf 3211553)) (node (node (lf 57728185999397) (lf 8486258964412544385052) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 87970325880864) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722695729) (lf 8191093047033168429088) (lf 62129722695729) (lf 62129722695729)) (lf 3244381))))))
set_option maxRecDepth 524288 in
private def p31342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc1878003000e014411b81fb035e37e282ec84d0ede3ee282dc28d040a416678390578c3217d2827c0e102e540960259039081e09d40528d750806175c4158d2f1a3a20c41c6811b0f82020400b9024a08f209c426877f0a0a05e2813c533079d407e81c90270816100c80f8ecd1da63b4462d90170bae11fc4158ecb106220048278e170a26137c24390471abd413e27f81270941411e044807f208b010422e501fa03e102c8239045209235c2823d039204e41246bb5045881640e480f90450a26411c824c0890105411e37684df091619fc6ba84030bae20ac6b78d1d1062048c4009046a08b40dc81dc47f1ae140de0449015001e01fa80fd0390816100c8229033203e40dc67a903b0bae413c677501f8816412480f9011104e21343f390558a0a106a80fd0492072409c201847f203e175c4158831100241548288f00a0ab100c81c901f0bae1bb4829501f9dfe13fc80f5053871a209c415884d10621e7c400828d040a17d430c8efd20a313fc818501fa03e3bfa827c4ff025241364158f6b0941412e12681d8a09340e48138e2d202620ac41888010816389c376847f1c4a30f42458d9d0246411e2518439010a17d42fb800f008618647ce83cea08b103c821c2752083020c0428039014940fe2018827207b175c6ba503b88fe33c281cc23920723b4411e87671cb940e611c823b047e1d9c73950379a5e40cc659502f904e213481750358a12106a819c039010e01fa818c129094140be284900aa05b00b42a883caa05700e4047807ea04f100c81385d72053209c42687e72041409e6ba9027011201fc00790151dfe13f480f502788163c147158509203e11fc77f50258686408e1878236a043140c20d501f9da204ac250901d900220c43f5841aa0371f1c3f7841aa0332c0403788dca02f1bb4769501188063c148088ecca02b022409b8072a027100c7158e17202308fc2eb500f88360a34806cfe10fd9402e3f3841aa01306bc00d50078c3a17ca802c0ff000e0142801c095010140060ab80849fff055c0ae8d9c8ee720c43b94ffd835e09a27fdc6210be93fe60d782369fef00a40354ff5807e0fc41f34ff3805e3fc61258fef835e07727e9cfd310053fb615a82b300353fae7ec80849fd313dc2828e389fcf03b40334fe589ee360a7f1c56d07de0f9a7f0c80f0f493f7e402849e9fbb3f747ef84eb09ee3c827efcfdd1e26138c78c4fdd89da140c27c8f0c9fb701a4033830901e13f660a9815505cd3f5e01483ca83a7079c0e94fd589fe106a7e9c80f10593f4601783cc9f9f0c2407a4f9b81aa116a1c1c67b07063e6a379c67b0de53f3618582289f97187c2154fc986fe0ec27dbc6791f6d3f1e42087588d3319e418385b50d313f1633c86989f8721344134f538cf23d4a7e0c30d1ea51a4e33c830b0d253efe16e83b69f7b066c1da4fbb832e0ed27dcc0a901fd3ede2dd89b69f6b10bc22e4fb3900e212c3f247a9908e1ea27d8c5a31f5f07b42ba4fad8a7a19427ccc67906163e627d5c6790b621a4a7bcc2ab06e603ec33882f901863de27d4c37d076d1b6e33286da85370c0c1bf829b07613de60a782cb1ef21de27d3c12b1a4120de157835705f619a41614793906e1e4a3e6c7cd108b211c42242c7855e0b1a7d2c5ab1f4710843194fa1855e0bec16146db8bb61b6a7cfc7a7108520ee0908d148fa321343bf47518ea21f4240cc83710311d4e3a9883b0c6d3e7629685748f4f214c3d34f9b8d5e1bca7ccc65d0d253e5e158867b0d5e1942160c2af05810b1615782c486230aac1884767835e08c22e9c969137a174c4dc41ad835a07ca371c8310ecd0afe15782be8dbf1b8c31c86de9f2b19fc068842f08b526264cd8989065e24b24d8c6790cbe26c27c9c6650dc23e46322855a9ee319e47c84ab38cce1b82556cab3155a11bc557439986d60e643d6c2cb0f5a1f221dcc6791ee103de31c8647089103be07b82d301dd0ed61dc82cf07693e4618586610d2d3e3e5b88bc10e322f127c6cb7317a61bf45ea4f8b826e3e2601680729f0f0c24114439f87520e7c17348218b1e1d3e3a788209f0b09947c1c02b00e93e0618386989eff00b41e54f7d84e20b2c7bdc7971ef3211c3d74f778cf226da7bac02d00e926de1858698834b0c0c18481a490b719fc21a84d70d5a116c16e86f28dd319cc1bc86e904e2216c3ccc8370f3108ae37685f4844b0894168822a93630c2c34b49af936226bc4db8463137d3dce18686989ee30c3434b4ad39ee22b4c56d846315953dc67b88acf08ca2b1a7b8c46908de2b124d8cf6f136211944d54f6f88d211bc4d44f6d8cbe1a427b5c83110013da621886509ecf008410080509ecb09542f34f638c5e10aa7b0c4870ca13d7e30a85e69ebb186c2144f5b80263d660518f509eaf07ec7aac03700a13d4e32e86949ea3091c03a4f4f8612088a7a6c305076d1f5642587d49e9721343ab47ad90ae1eb27a4c56d07cd3d1e07081749e8b004c1e5421b843601a27a1c61508513cf61c286a71e793d06425876c8f1b21043c64f3f8a6e175279ec67b09aa1c9c3794f3b8cfa07b41734f3987061abc18c4f37860a067407a4bd19e6e2f442c38aea9e6f15e42be8aec9e6b15e45cd4f33852201bc1344f3181a2116a797c21d041e0b9a5d8c6750cee2ec20e9c5290ac507260e481d30035) (ReplayFast.packedGroup 6 0x11fc7138f0521660524862838d0816046c85e4787a16a406c3c350bda0a21db4425879d0efa0a340b981f501ba038485e8cf0a167102c71390b3218b12146eb50b3881642ca861c4e101ce106c0be90c18fde42fe3e38786a167046c8198cf1071a101420180a901c2007c85988410eca02dc15b83270572040c737876d0056212c412879d0baa0a3429981f52156077a859c7712165424685a90910efd3ed633f8fb4a17b00e4012808700c9429e26190a7216d42ee35c86bb1dfd42e677b86bf1de142de6ba86bf1add42d61c68178a16710140549051020642c60a490af861e42b611b90ab802e0212854cf39046d429e23f8d6d081635c2852c0a9016d428e23f8ecca143145c213509f836a08da84ec63b0c8a1b8284dc3fb084d426630f822aa12f197437050958cce1942823c02b208d424e012809d00e54246426876f20a141f683e85d6a11f09343b3508989de41e6073817ca0bf04947115037825a01ca3dfc84d0f7d409618283ae9bbb139c250472186060ec2261c4c3204a02243908ddd098640947688403206e05240a88dc720a240e4829c7770bae1f1c41750378112100c81b807f1d96003c03a8239203f175c4158831100240f26eec4c3204a0224390901f204a41ec26180890806414c0a4815120be37742eb81831e1641be28d8fca9bbb130c8128089203e41ec829814902a2417c6ee818381121bd41c78081001e405403986df030623726eec82510961db4828908b1bba146c215505f880a100c77b8dd3200b175c8028824a0a7409482484c2a07b110425150259abe130c80f903d1ada40940a88d1d012e40fc20181231aea35bc2eb8517104e10ac426861f0c361e7c6bb8d73071e02041468039040a322a81ed03f098609d4201902502920544829903ca00b212c3b69004a0a7417c68e50258986407c6b68fb9812e020a6edc09710bf055c04144c3a03e100c7dc90251bb63b347688e171d92023481c85d7104e20ac42688310efe217c40084c30e43045c7c444c3a0a63b4c1c984f50e42130c0bc50538c3e10ac270851509423b2a6edd025203e376c08b81251c46404e0468f88a023003c0404ddba03e409483d8fb90806404c1c69079029241bc04690532112213441387fd2022175c6ed90870942121477f5089811a1dfc0b9817909c210ac040800f007201cc84484f509d2422c099908d8c3e3c02845c61f1bb942260708cf0a0a7409480f8fb9202641e40a4906f011a0e3483d8405080641f480885d720a6421e27084f5085641fe30f8f0aa0df0e3483d84031de63bdc2eb8827109a1dfc2778178a027407c81282751c46404c04688251056212c418876d100241d40a4906f1b3a41fc1da8e2d071e224446e81330dbd41fe30f842b09c214542508e24a0df1014802d06f02013ffe00b82369f73407c8128fb9022e3ffc70b8ec9011a01cc007811900fe05746e34fff9f72401408f81251ffd41de711811b1ba540167dc812520ed3ee6812901f200a3b44764808d1f7241a611c823d1f0639727dcd0051f72122c6e34fb98806401476885d7104a212c3b69025203e3b240468405010605247dc5005a04a407c201907b20f205240ae907f071a40148348ddb0bae209c426877f209d40161c6901f20f6100c83e85d71dee02348418e73200a33d4842c03901014016202802103f60a343cf87a1109a21043b787592009420e1268f82a0fb101483e5081810e0234676507fa0f2052420290131ffe41f6412884b0eda3ee283cd01f204a41ec83b838d20f141ee11c823b047e39cc77b808d1f0541e680f9079206641d46765079880641e42eb90751ded41e6413882b109a20c43cf87c1051a0d0c0fd830f0106021404680171cd609341175077a04a407c7119075811a020a839c50f085540968128d5f024a34ba812cd5f203e100c81f8d2f071a40940a48d6d1aea175c413884d0efe05cc0738c8b20e300e40498080a04b409481fc23f1ae94096697838d010a00e4645903f109a1e7c0428017001e0a340fa840303f608146ba8d411ae6175c41588310f820d1415b855103bd407e80f8149081640940ab81511d9a40446eb882510961db46b88405011241bc08f8100a0df0c3c836c23720bb005c0405025a03e052481c840b204a3b347688e1702ba371c20185d7104a212c3b6811920a310147dc5025881640948288cf1007202040438d70a0a340942058e2720220e3481c8827109a1e7c146877f203e05240fd8d711cde00ac8278117208f093403c502f8c3240a637585f4a04b407c0a4903908060574823902520a240a482e811b1bb6377481785d6a0bb0e34201905d1bb637742eb8509105605e4835c8310f0541761c68405080641742eb8825104e212c426876d0efe1e7c0808179051a0c3c28481fb1cea418e1268232a0bb0e342028f0b0a12414e0bc905d0efd40a682390511c5a40a48095047a072407c0a4815d20a6418c834811b208d41a68338ca0a08f100c82385d719ea419e01c80870101411e1c69046a0c7407c0a4903904ea418c832c11b1a39418e68e8403207a417e202882510961db4080830f1ffb08dc7fe8232a0a732cc01c8081010e34ba828c6ed08fe417c1c690390806414c2eb8eff20b641443cf9061909a1ff282fd01f029210148098fff1c4a20944138123109621343b687570202)) (q (ReplayFast.packedGroup 6 0x406451847a3881242bc71a903319fe0e34094881306861f143e087c7106220143d184a1051a14041028f1d18eb438478d4813881242bc71a838d02521aec78e84090dda37948198cff0eb208144094759880a0a343cf87a1109a21043b787590206000c7aa4813a0ae3c6a3cec77b136e11844099065081205743ce811b0252377a3ced06502ba05241c6823f0812100c3ce85d7104e20ac42688310efe1e7c3e08801068631d4251838d068a437e059817298eb0c3c1c6823320ce093467c8e7703f60a323cec38d047e101435c86bf1e26377c3768c7502021db4425879d21be3c3c870c619045531d663a9087861e421a86fc28d040a419c67c5065824a4192843c5f70bea08dc30c81b5036615d2832c48b071a08fc201904b08120504819838d047e09d435c86bf1e2633e407390c9040a3c3c30c90d9125a421c44a504b8bae20ac41887c12095204e11f89b708c210242018e2f0d7e175c41588311002118420489b71c5e04ac409504ba15e0d0a409c461081226dc81e8e2e8ef7118420684091af611842048d7f08c210244db8d31080608fc821814902ba35e435f85d7104a212c3b69064897b204c3bd4177a0a2038c3b684bd02ed3d2e08d8d1e936f11844db899b081a1024201847f1e323c5c71886b9071e08fc2eb8825104e20ac425884d10621db43cf87c11e960524092840d081212148288de09e973d2c1a282b72095437611c823b0ece39f23dec34302023d043de50d991b2436457f49b788c2103420489b708fe3c5a7bdc2cb1ef609ca825c38d206633ec14681f503f6021473c800f002e412a86dc11b14cd43660378a2ca0cb347c08d9050936f26dc230847f081210347188f4b071a41940a484851bc242a68338a6719f54196204840d047e40cc67d8485010a005c854861920ca3c52862c5330ba942a663b90a90be93d2e08d8c6d890a37824dbc461133711fc261c40d081235ea230c4c308c23b444cd8c6d136e3d2c765506990621d6a7a5c6b71da6316e28d90c4936f31b44cd84611e96145c04b90a1085611fc766861b1d9e3b4c62d83fb19be08142768685114e26dc4804f4b8a2e4312636c99b08c23b442618e1718da3b2c35b8ed31abe4354270861f011a10a48348ecb005a0fec1fc807319be3b3c08b820501ce3d2a86ac08d1f953d2e6ea8f4b2119434e220849e98db266c2308e1704ea11fc7668c6d21a6435286bc0cd1fb543560468e1704ea10ac30f8ed3076a0e4c27a88d6a1a7145476983b521a30e4c85bd0b70846107446850b791b2107c5b05039840a405e0738dd49e8f052c2778f469337118476884c31d92102c81c8ecd13363b2c35b8ed318da405c2708513216e385a85dc49f208b41843f3501798da1184764840b1d9a3b44261899b1d961adc80b903918b642ec044815700fe137c2439044a1773b2c70b84ff216f00b4093908d109a1f9c7ea50a3828201ca846c403104e1ff42ea849f20ff14cc83dc439079d3c06413884d0fcd31b62308d5e93371184764840b21451186261899b21761184207907f216e41ec0468f011e16146c636861f08520fe41fd8f0720ca33d2780c4610986266c83f90b7011a42ec35f8f010a3631b41c6861f20ce09d467780e711162364845c305075e0b74079507f8986266c85d846121160234215908d20fd433e0548053017243363ab8763909a1d8a846d0bb0d7e4232864c38d00af039c02b50c787f218c2845c4c3133642da844c3fb1fad421e79b83051f430b741d7499b9f4211842618275011a421c28b8515076a42244cd8e2aa113145428b86b91c5a266e071838d005a01cc25983c9083a0fec077899aa10f3e84230808d081e41ec23f84c304ea10ac8448f052166187c71583b5071a421c46b5089884e10ac35c802d1f160fe41fd8073022e04cc844908b0c3e38b467b838d2187052c53350899c4e3c0c6789065871a03941028057803e015c146903f8eb221043d04fa19aea118426186b91f4214546bb4fa189861ae423090c709861acc230847f207e4324697838d090a4194215842501263e8440787851ae242246454fa1890a09d4201882d0f4a1754146853303ea430c25784470782283c51682691f4229b2865c3850de5432635c80970856431e30f8d76a18b025c7e550c3827a12e284dc09d213542f607180b8a14f186c2125091803e322a3b2c8410ec9416e102901b81ca375600f805694db06bc0ef47878072024c03f46318c621092230c4c3214e1e1c77b90b9047e1ae477c847f2166118424281491c460e3483b8dd314d3419c6768a6781c241444f1c173097f1db425ec84b0ef911862428ef31c460e3463590771ba6052c041808500821184270909088c312fc03789e5090212f423089e2897f299c5348a6b097e1cc45364787a14e130c205901b1baa1e1c82cc08910bd375677d86bf1e0931b671586bf1c491e1e261901b217640e48538c6d029205743c38e2b1dfe3c2c1c684ff02521bb485a90670f0a33d440787a520b51e1e35f8e251baa046c282878698db130c80d90bb2072429c8198c6d1c563bfc7858cf5071a1bb482c8205051a40347ea4c6d8d7e3c046778c6d09163752636ce25071a1bb413a811b2186137c2438e2518da117428280e705a60b7406883af1331406e853901b216740540449010a037429c81c840b0986) (ReplayFast.packedGroup 6 0x187c83382751a06283e07390d92116222a4f4c08d0eea09d486a83b50dbe0e3482b882d871a4194790416d88c21034326813d02da3634270823f16ca360a0b6c4610c9a42dc230840d0c9a04f400e8775080608fc0b6842b0c3e329c407882d0bae1e9635c86bf1e4105b611f8461081a193409e801d0eea0e3413a809302da0ed457f861b0f4905b611f8461081a193409e801d0eea0e3413a861f02da283c4f4877b022241f20b6c275027a1184206801d0c9a1dd41c6823f0c3e2bfc0a1810b047e09d408688b10ef60ebc5868a6b060a05b44b54aff945a2bfc0a1810d0ef51e963d2880f194f200c6c18d131b1d22c637785f48f0b19fc020845e8eeb38e4721823f16ca138469a808d0856187c27c8e44827b04f4092801d027a045c230840d0c9a05de8098d34827b193400e8461027a05dc255901282ef103413a8515076a392c69a413d88c2103400e864d027a404c04681330856187c83a81490eea390c6f78f2b071a141c0bb47758292186c30f840d047e22c41c690670f4a1dd44078785209d1dd63d2880f0eea414465348b18806368c72290510d72414a09ec461003a193413a9049071a3fe485b813d116210ac30f83b5112122c685b823f02920e3413a90af0c3e186c843413d82920e3413a823f215e187c30d83b5210e04f4084877b11610c6615883810631421e1c6840d01261e94407878502e6038464847a5847e0e34201882d0f4a175c35c9086a15f121483ec5f5070a058c16982d9075e3ce483e4ff988c200743269049071a09d485b823f215e27a430f83b51ff2020a4f4ca2d147e27a4507816d0ef624b41bd9024a16f10346c650af890a04f2846cf392159421e68788271e5141f63bd8afea093103469a503fa07e013a326c01d0c9a11fc08b848b20262006400811b02523482400cd33024634523e0c6bb2091193623f801d0f8209d40469027076a19344008e4b871a42da5b2c4030d7e31d2400c08d204e1b7c13a83b51002392c71e838f0d762372400c08d204e1b7c13a83b5047e20047258e3d071e1aec4db480189c2100c5b285d7105620c440084a11c7e0e3c4db464d803a1f0483a815d02c2122426d864ca0cb1ae446e464d803a0234215861b010217dc00b80430cfa15d43268319046d415e35f88dca09b420c11250278a1e3f2a802c6450aea17da689c6bb13c3140425047c188fe1f0469c838d200a007413a89e102c205740a19099076a282c3bd82b109120c624f0c27521320ed4813827521321b7c1da87870916050c50589e1145a28c4515877b02da186c158891f010a3ce40218a331f0e1bec4fa8d13040a3cb2825c2b10631401611c823b0ece352a3e0c01d0f8211fc80250498a022dba802c38d04ea4012813c48b028628b420e8a26a00b42641da848b028628b44488ff98842289a22ec67f08b91f0600e847f213208fc13a8403076a1b7c5b285d7105634ec418838f0f822c041a1830f0ef52d9635c86bf1c7d26de5ba841d16c9266e3b680b910961d82413c20505190156073804e803b1184204801d00aa103476b81570eb341246b04405835e08d200ec05508c21034204801d080a1d640ab81511bc242cc0918f0c880b015400e808908c21034204840508061d640a4815702a23c5c6f090b30f3a3c3435f90048eb30154824801d80aa11842068409003a055c6bd401d88c21034204801d0eb220760958d78803b11842048d7f08c200744cd84090f3a100c4db904a803b01548158461081232342308409081a35ec23084090f3a266c1c78387136e35fc02a84610812100c2eb8827105621344188757103a20046bc84a30872360428986ed09123fe437086650cba1d0c30c8d7d040a3d5400e83ce9ff31d0439f86190d0235f41028f550b2a007481349b7881226dc35f8d7e936f10246bc479d847e43723acc47f1af505be217865080ab118420487591db6015411c823d0ece397a02ac46108121d6470c8055024e3b542048e190812121408c8dc880ab1e7423084090eb23b6c2068ed7080605bc0a4815d1b9226dc83e84091daa3fe42048edb0d6e3b7470c840d1dae00dc8708ed901ce081402a8757005a213427d908c936f1d644db84609ff3419c670416f8f3a118420487591db6103476b89b71daa122c0b74c75a09a175a0b7c4091c3240cc670840d1dae100c6e48c750bae2094413882b10962134418876d0eae1e7c40084a10a023b743768ff902de0a3410285f50c323b627fcc409206633842028ff901fe18640018ed9203308147aa4c7588121adc63a8edc9ff327a4535806f113531d6204840d1dae1bb48198ce118be09d40418085002e010c11885f50bee093403786191cbe089476c8f9d03f614dc4fe49b7881210343d1c47f1dad1e7623084090eb235823bdcff904d11d66230840d0812100c4db87591e1a3c5c71886bf025208fc1c685d7104e20ac42688310efe1f0440083450686128c857814921bd1d663bd89b708c2102413a879d18f63c4471a8129071a43743d1814902ba37943ac87bd061e08cc11b9067049a005c0da8cff1cfa02040fd806f09b631d42fb85f5076a3ec44fa47bd880a1ef23acc46108121e744db877b0f4605746f290dd1c6a0e3478881290d763c74376875918eb31ec84347598812419c67f8759040a31d23d1c40921ba3c4424587a29027))) (q (q (ReplayFast.packedGroup 6 0x1b4081410180da04021e9c3bb07a50f661dd83d887af0eec1eb47c78af63cd207fc06d01fd0aee15482ba87ab0eec1ea41ab8fa606aa3ddc7d30f751e6e3e9879a8c6f211c31b474d908e1d323e2c7c70f891e463e387908eef1f1c3bb47698f8e1da2216c84d08591e2642687888e9321343a4478b909a1e2a3fcc85310a11fde42988148f6f214c3db479590ae1e523f8c80f10c1032641880c88fc720c43fc474b90821d2a3f0c841103d1f6642087f68f6721043ec474790961d1a3d8c84b100d18de41e86368f5f20fc31b45c990461722216c7f10859101e3f184068f131f8420342cb8f660b2a3b5c7b105951d363d782ca83571e240d540c98ed60322006c74d00191d263a4800c8e971d2c00647478e8e003239bc6791f811a6639b86989f5f19f47d74f9b8cfa3ec221bc4371f353eae1858faa9f3b19f47ce429b8e620a6a7b9c6791ee53db633c8f6c9f0319e47c046978cf21a5a348c6790d2102b615a80ac8d2b19e434a42c3855e0b0a2bac67d0ae93cc633f8f3088b319fc22c445b8cfe116a22fc67f08bd26c612787668b6316c44d84bb18ce22ec2821c095207f0114040480d9062203280fc02f088e404e2ac83ce98db120c6365009804e40227fcc15120553ef611c87669f7314fc2a786509f0710041e5424384861d9a79cc4851b9100f6173804100f900ee01d803c94d3026c534403d807a0b9a76ec1a904613b6e04f8f8a8f3b007c3ce4a69826e299e01280728ebf1f1c3af479d81ca013a261c4f1082d118635f84a083c7039c27d817c830700dc02a413d8306078c76d813d0bf23b243018edd081a08ac76b41e3827a10243028ed0830704f40c184610bf2130c0f1879d081a31a453381511e71299e0f180828f3b020c0a885f91f05078e261813d03061184044879d098604f40c18461011235ea0edc1e30026076a3fec04301011e762068d6c898704f40c184610f3a299c3fe840d1c623c341c681290986419c5344f8398ee3ce63e1906c9e3f19943704df188621242534ca6b19f51ff62308a671de6388c77884e9025212843fe884d0efe35b45348083029242d26e9c15905cd29a6711838d20f24202533d0b9081a3c3435f8f168f3b37c40a4879d027a060c2308a69081a38c45338dd31e3e37826e9c125071a42a2534cdf102921e7409e818308c2388c6b6905f14d2374c78fc1331f1129a61c68a689be31e740414c6d890219423e1cf390be91e760c1813d08c21e740a487c3081a38c4533808719f631b41c690da94cf10346bd47c3829211846b69081090a388c1c6907714ce374a3cec13d030611842fc879d090a17d42068c7721191e760c1813d08c23bcc8219081090a388c1c690772186374a230c4090816181478241838f3a217c09e8df103061e743e1840908c20e3413a83b508fe1b7c46e47c3827a37c40c184091f0611fc78f4343901e0c3c3e183429e97087c17348259e9634c23dac2cb0fa61ed23cec13d0f3a02246f8818308122092725c741212e1d0a3cec47f027a17e413a8df103061024230838d0f3a3c7c7c18129076a1b7c5808e4b00de28c27c1c6bb0d7e3c7278fcf110c063c4a725c3b5208205740a18a0b0ef605b42fa4df1827a17e4115476f909a1dba3c1d0690f0537be6f781230252367a6f7ce2f0236377a653c303075d29ae27d8a6a98eb05f43e8c7d10ff929ae25087fd01ce21343bf817c941f052485648259afe180c6c044619c6a180c71b418383063bdc3068f0a8307180c3028ef8827b04f400e8461081a209408b8183202635924dbc1510105209e6968d1b023a358a412c13d003a1184206840303063b9c507808d14d6209c76f882520de3ba435b901e904b3b7c773808d14d6100c41284e1136e023430f90671c361f046724aff840a3752412ce1b1dbe3b9c13a842b0c3e1b7c77483b51049209e2068ee7141e02345358275202642cc70d88270a2a3ef48688ee894d708e411e8f831cc5209e206808d0856187c77483930c363b94413906719c9209e01b80e1003e40fc4134a0f881a35924dbcee90d6e31d20c1c01d0306023442f89b693d3075411249b7803a060c23f901320ea05740a048258726140435b8b6e8f83039c077888a8f7b0e4c35b88dc8f4b007c7aa476d806e193600f8054830700746ed847f027a007413a8d2d1ac635a484c83b50dbe35ac1c986b70a0226dc5b74177805e0f2a0b6c2b11e7104f609e801d08c210340b681171bb6404c7dc8151023e348a0b6c01d027a025c230840d02da05dc0c18f1f216e404c507906f025a3cac6f7838f0d76020c0408149002e408c3de4183881a05dc04b8403047e193483787a50bae2094425876d012e41bc809812d010605240c187c0905b1ab437947c1a0a237c23bac18501051936206817718b608fc2068d831b1e13e45b24177a166363404b85170856187c85980830292054411f82750102005c6c7838f0d72348c3de830f0ef608ba0b6c01d1bb604f609e864d003a1184206816d022e05dc09490131b0505de08b817682db04f4326801d08c2103413a8775071a05b4046882d0f82283c290861f13d1283e11c823b1f063a224f4c08d20ce09d45078d0c8f833c7c215861f076a1b7c3e08f2a905b00740b6808d08c21034326813d0eea0e3413a823f13d213845b28a6b076a1b7c4164a6b811a) (ReplayFast.packedGroup 6 0xa43a54805888241922e6c7c51009101e2e885cd080d4666732825b1cad465e0a8807ea32b00dc1ea5193861a03d28c8c3790ce544ee0aa808287ef0fdc89d518f8b623dc41e6518d8a2e10aa8c5c37b2095462634e8672a30f19a4355904b059e26c4160436d86da0e5a8c2cfb30989460e3028806a3031a9c3794f83805e3e0a8bfc6170be545f68018815002e054483e8236a2f7459c40347ab84ae01e23c9c7930f550e9e30e83a6a2f301041cf47cd8ce21f341ca5177a2d6104a203c40722eb3dac24e517382ae01fa8b8c4ff082545be3c8882ea2db17f40108f55100e45ae3af87eea2d31bb426f4f838aae3e0a8b3c7b30fd1459630b87fd221a179a76ad045094938660ab88148eb300943ac4dc98a5a0f9a3acc08700e504f63ac813d1c3204640938dc9090a3b528b1c4011efd4576010914ca297057c03f5129802e08c279cc52d0ca13b66244848718bd3b5e1fe91289d9304cc0394d6185de19c23f9c0b9000e013a0e4c0a9229104f66b087591c3200b409e8ed503921104043807302823a4c76b84e90e963b242068d610eb23864071844f08f240cc3f981490f62131a3a5c03907e21d2a749c15d206533860a481748f471f8c3ed41c98f46011409e8d61005a07247bf83c907ca19ac217844883931e8c02287591c323384070813d1daa0fbc76c80ef1e723a4c0e48205028237543ad906b2296021286bc78302e91e8e3d18ce0a11b123c2468c5e8f471d6470c801f1d9200dc3d1848b22c9317e2a185530ca1317604580828f471d6470c801f00aa1d5c3b78dc90152214485880fe827b35840168c5d18be04f43d1803f07e23dfc1e4916307cd1e8e24287a283933a4c6b0802d00f2338400f83ef1db208146ea89170eae08943b181c903aa029c84683ce8f47338400f87591c32358401680e31b9202a43d183c9087202e48ae87608f4737240548ce10eb204f470c80e307de3b640228f391d2608146ea87570ede1e8a79ccd610c6f022c040413d9e7204f47648d610eb238640549033029211fc76b840d229213bc227876f0c6d397e86b8066827b3ce467087591c32459c7498ec9006e038400f8d61005a02a407781830eae1d543b187d5017210e41e483cf080216bc2a885b30a96397c09e81fb07aa11944ad51679ac23d46016808b1ea145968a68ed6a2c714b48875161889e131a8afc0d908bd3d2e1088f4aa00b45242748f41200945767a087a2a2b719942ad5159800e0f528abc7691009440e0d7910281fb0c3c07e515588ce05d28a9c15f02c20b9a8a8c4e9093d453e13e8a8e8f4745243d1514d830600dc824c40d2091452e3ac8e19029205740ba84e91dad45260a580fea28f010402182e69ba7056c6e95145897e05d28a1c5271205450600b81dea27f17d42cb85f6a17b110485e513d815202e289dc03f1e9143c62ab90f09eab08047aa513989ce127289bc25500f144d60448f88a26708c40098078a263009404d8072a25f09940158078a25b095403b47718eca1dc2895c1b50a6144263319108a253152c7eb51278d560c62892c1572055448e04787fd1fb240aa890c08f2109447e2ae858ea23b19b4163511b8c5a1b342f451198d66127288bc55d0be544563d987fea22719a42f55111808a0f9c2b5854b078e443e2238c6ca21b3e742f9510b8492179a425c611109544261808694a20f155c0bb510586020b0a881c24f03b944062418485209543fe12482308d8f1b1c32850fd82a2021287dc5430aa631b287cc48d0ca143de25685ea874f025440a87fd02aa054c7ec8f2f074e0a9a87ac5e30da71b4c63650e588624392879c6250db943c612c90d0a10f0924843469f804a026c12a80748c6f202426345c98d3e18dc2e4417f82fe01f2840c029210143be36685e2a1db09547ba50eb81ca250a874c3cf05fa19bc161409f813e439e12f8f74a1cb1aa484a50e3805e155c1e750df810206040424fad8a923eb23b5c8190ed543762a590c2a1b7010417350d98d66128a86ac42f08b5434630b85e6a18718442f3505da0ba08c285cc2fd058542de26390af901a1f6a854c5530bd6199c1e750978cce1b72846c4390171422e3ea8754a10f18a42a585e6a1030fc401f8066a0ff18644264fff8152048407f47598eb205446b0808901023ffc83ec6b1063141e635b86030bb141de29b858e8e8f1d1c3aa8050a0eb0f24834c66b0ab54196271849ea0bf008c0e3907f017d414e01f801a8e970f240338f9507c9040e118823303520c3c3a587710205414601081fb00a1413e05480fea093113c3aa87d507a901c60158070a00b1fec24f4fc1813e3ec2038c24d00e13ec61238f748a8306c42a047cb83ca09aa3dbc3970f6e1f2a7bcc5f30aba0f5a7b7c3ad0c420a9a79ac7bb10b9344e2b8853090c3151c2ac865090af197c2cc852d0ab50f6e2ae83da80d300a401f83f100d1214e21c849e90a302a4081484d8dda17ba2a0c5410ad214c2425c56d0be5211e1f883e49083120424185470ca107ce2b781f2907f113c1ea483d808a3f8a418c04500fd208e01f9008903f01140424815812a020a407c6412009201e20484148fa7059c7bc46e78252344a0e9c67503a51a2623a8f6e8acb19d42b245678cea159a2b1c6750ac519c633886888ce719cc37343db87760f6a082c06d020903f603680fc8207)) (q (ReplayFast.packedGroup 6 0x405a533c0e302e905fe01c817f14cd48862828410a43f022c81f51438d76450a90ed0450941486e3ec87e8812300e404880809eab00847aa521980a6433405b5217870617da90ad16b00a1484e070804ca423201c907c7e91f8e19327bec36b1ef948360128074a41704cc533520985fa0afa903c24b0ecd48160228f48a407098c8ee52018332061441851ff810a063404051fd89ca10628fdc029079947e615583730f6947de1ad86dea3eb01142b883e6a3e7182c20d51f1862a08ca8f7c24f080947b623f882ca3d7153413290c2a3d3022c7ba51e784ce01da8f2c38d051942de04980391cbe1e1a1eac037089e42dc1ea51e3823a03fa230c12909d211828f0c3fd1fad477e1f683c6a3bb06bc18a823487af00dc1eb51d981b2116a2f2c54d0bc947461f683c89fb7019c1f280d11fb546f63338448a36f14140738b230835468e04481571061450680482e11f0d402602e8fce9ff7181c20d419180be06440774feb833a017c077472185321c827bdc02d079d2ec65368268970f17e420b4b63a0d62d7e3f5841296b7183420d4b3f81c22ce615c891a806b00d47bd4b23a2d63752590c04507c92c7e18283b2957f0b7416780f49573422c6ea4aaba2ee013a54ec00f2281297e0a48084935f0a4c1da48458032077a3e7c5b904491f2601483ce8f5b093403a4797826e01da33bc4b1078b199c36c43a5827601e21cdc0630b7210021b3c6050c023a721a5c45b0d1106264308153805e0f3a075d1bd158615fc55f40cb8816468a02dd1b71aa101663cc87ce80770d9c02d815300b212b422380cb078a00ec16a830518da1d1439f85ed225500ee065800f00760d9c0a980f305c20b947f540cb81d60d9c02c84471ff6016c2568b3f08fe054c7ca803b0906121437a8f97135e0e646368b87019608c418d83a504a603cc12591d906961d1439f82e9061217b489583bf07c6062433b847f23a106260b28187031109b6139879b103506260c48b23164211a458f418997620624136827d06db2d745b1846916b509b652f8aab153a2ae455f837706da0aa406381eb0f5906265d8818914be2a7455c8abf06ee0aa406381eb1ef906260f2826d0f2e1e5442287c907362ce45b18b5f0b063582075c059088e12b4257805b02a6120c242802d1f1201e40ce82510e7e2e1c33d89ae80b3016425c8137031101668598058819f05b42fb40cb819e032c00d405986ce1b2c7fd86cd236612042418059079e03ac7cb88609ff718642cc8725a37631b202cc6cb0d9a1214009802f00b219f44d7823102da3fec13440eb8ab614b402cc5f30e4a17da01dc1530902121453480eb005202b401d83cf079201641fe9009003606d40c486cd0d96156a0c4d1b300b6054c241848509722cfc5c381930e8a184c7fe403b890a12040a980eb015a00a4076836700b612b4223803b0e7e0624815403b8cf61bbc1cc803b00350d9e158863f06cd476630f906f033a02843a286d104d146ce09c86d1097145f60fe8ae28b3314fc8be405b80b6054c18686970c3219e48d985990be546ce8be8c6d05620d9a8d8c6cd239145f62b4912a80b7054c18686cb0cc2197c25c8139090612141e383cf0026016c07982dd174b412c11b4ba18ee61faa5c3c16d23161cfa59fc3ad0c421d12472c1fd0572071a0d1c6130bd1054e242848302a604e409b81a28a7b14f463640d581aa006a3e1c459133d19de47288a10b0623a21ccc2b3036a31b21b3cf97135d068e86f917d001e005c0228039008608c411b82b102da412c3e185f7059e184c30c8f9d04d215d411481df0c760b0a0a9c483090a3e5c0a991b323621b348e4907d170e26ba0a9c36702ca0e9436881a7034612e404b808f00f6054c223824504a2092c1298f97090211fc37a89af05620d2c636845b23aa4764112840123a22e941cc8d6d1af6350c227820115710e668ee899f09d62e8434b8b2115762cfc5ae867708a20ba41548398a3bb36346a3916d1ae12e966488c8b174a32328edc44f1705476630c91d78ad217ca8eac57107d5474e01b879ca3a310046c58d73089e2e846be4f978cfa19ec2fb4367890212141188233002e0acc0da8081010a062c83e86d106ce12e43378c6d1f2e19e439f48b98cde0b1245bc23b1a9522d645b88b508d222e25c3c6cb0cd612e24d2c381046d216633086968d3b1a748c486c10ff221624cfc99f170e268423489a4970f11b42358b8c933f2e0c4cf8475170d0e6613e81e50731473e1668696a39b13ac20cc40b083124e60578938922b27ac4f284751229472e10281fd1999472630985e29ac3195c6b04835908a20d28e3c9fb08ea245a8e2c3bf0971470e5268b47238302bc4e651bf88ea255a8dec58b0b022e628ddc67d0cf617ba5d6c079002608d2023c04707cd2e962278ba189d62e0a5cfc9ed13ba0c9c4ef49af846e427c1598c6c8d1326bc3448b9f08d6119c5d24b9f974211c45d6468988e61a242368b9ea373166c7ce4abd957a46e45c98589173546e62c3858b17292af65608ac30b0a2af28dbc44f1aad46d63058806a367120c242917d236241f47fe8237002640528d8c1a3231642b28d7c61f084946b63028416a3571bb47fd51a98fce45c28d3c03f07c946962058788a34713ac20951a1811a01ca8cfc4f7082546760888236a33704ec12d80768e97) (ReplayFast.packedGroup 6 0x452e020914aa51719f433f804507d54a2627284fd1a1d0eb6204840b19e1035e04a885f2276185c2fa80d7054a19241d686f2a50f139427e8e44a50b19f41f5462d8c5a08aa941cca3039233ea2f2c6290bc94a060a58100a4ff13cc2848f20a4eb0524938c6e5099143e610b80649fb3123c87c434d83c20d342f5441989e6106279dc7e723f90b0633682c0807b3f6401e40d7a2fe02042fa82a3054a020c06b838506063cea928c6cf23010d5e1ab81daa00b15b48bf422785460a94181822691cb008c47242f1850e0bc21eac40d07a9209e2049170885b047480243bd85de209a01dc51900750ab61de842c83570ab40d551dd84a60c4a81bc089206d46ce12591dca30f14648d9434d869a461a428c12110a1074e2be81d2917300b41e442ff85fe22e2925c0d11f6910de33f84369f57197c7d552138c2e17a289ec6d70bd53f7e7d984c89fb713f420b4fb181c202da7acc3f11fad3cd620483d686270c4c1194eef84ce01d2776c4ef1dc7113c20684c69ad7142c215409f813e35aa769c50514cd3a769258f889cd314148f94ceb920e2e840e443f5813a009401f83f51fb5027e04f906719d50dd61ba84c89c4318542154c6588161394209490788163cd2427c44b08f51d4e3a9884f0d81072608c81c88ed302d44bf43d984ca17aa1b3cfdf0ebe1da43f9409f86ce35ac63283671ad6027c0458e9c813f241c073809f1dde0f6409e8d6b0c0a10543f48fc71baa08140fd8eed1cd240b41f7876d1da5241e1b383d9027a35ac2048ed30112022c0228e211d3a3f8c0738eed0a0a081459191f2920b046489e43679ad63dd412389051cd200844838ed3013e3bbc1ec813d1d3a0d9c7714905920a35ac7ba902d04ae3ec2483c9071eb23ec61ec813d013e3bbc1b389050c66239a7acc9052409241e7d88d6a920b35ac7ba824707b204f404f8eef1eb20fbc77685fd1ad63dd40258e9d0c660814455822503aa3edc48289090af6241c1ee81ed11ea3e1c236888a9eb335ac7ba809f1dde0f6409e8ed3048e3a741b3824d1cd20084771c1fb24290f666b5802d07b23d6474e488787da10a21eccd6b009609d493892751dda081404687fd1dc63dfc7bd83ed1da62ae490982291f0e0b4c7da83d9121223dc20e925087b30f6493e841d111611b447a43d987b211d4443527d910a11b44795213915622a4456841d07b2229a55cc6610d210f6601b857b08d211d455c83d89dc735ac0468f7524ea3bb4102927104ea00b40258ee307923db44f488ab114622b420e846f114d3b8e6b5808d1eea00b48d0811724ea3bb41028439077e109c27084a71dc649ec3ab8081010600c40c28e21242622840ea8e68a4f7418424f5279809a49de00481c28f1b1e343d052759ad649ce1fc861b24dd49c66b5809f1dde17e42ff8eed07f249be0468428a4db4004052526b87f2499a934c55d200d499e2a88176a1cf01141f3507d8fbe1d7c3ce409f813e41f2774cfc70fd2467a04fc09f1da6439c09e84091f8e1fa4774919f1dc53ba604f8ed3006e1d543ea847f10023ba2873cd6b011a43b46b540a38146439a931c0ef10e541f604f91d31da5319e01b8800970f0fe42a583ca96bf127c20584b19ed62d7a04fcd6b09623b8c5c3813d09ee319c8718f7b1cd2152c7768201013e41f4710409f813e3a74888d1f321ef45ac80d507d98ce438c7348d6b1ef6152c776820109623b8c5c3813d09ee039c6ea8fc70fd247cc7a88e9c98cf12c47718b87027a13dc21c8c671fbe1d7c3b4801f01ca1fca633cd6b09623b8c08b8f89024e31960448e20970f12c45c386150bce17a42a986a90db92e1e12a8d6a8f2f038448b44b1970e0fb4258862f0c4f026421444b1a0fa2e1c1f684b1094e1092258cb8707da441c7348e9d03f641f425880e50096189c2ee82250796003c4a683e508fe3e52258c0e5009612c431786271d3a08947768205129a03bc6b580a10f2d12c621284b10bd12e1e83e848118ce31945c38eed07de44425c3cb87040a080474e8e690aae096487b4b87827a319c632848318be406c8b5847f095a3ba42f1840b09d62e1a83ed0e320fa39a4776820124c6477c09e901b1f8e1fa4065847f1dd1498e6338c6521f541f61f7854b078d3e7e01483f107910446088907c9e6b13cc2094edd885e116241fc5fd100d203e1fd84288d4b3b740e14673901e412a1ffc09d07fe3d721bac3750d4a0c4479a8672904f498c7cf8d609003103441f47cd9002209a17bc2f70ce10bc6178858b0cae1c643e6420983ca0822932c5b71eed498e32b82ba9ea719a416047338e660c1c7a952618d0a364292fc6590d8149761f98f488603198c180525b81ee2aca180c3010d2d496618086630581495e31686cf0bd149567e3804c9f930c1c3968fc8a41b02749065253860a03c2928c90108d62232927c661077149361ac83b4a497045c869524984a20e92923c13b245149160998078a48713dc20b50a1812e4282117c2e7062608ba920c315022948fe022801aa47b025c21352138042484a91dc23b23c948e690b8236a46f3f1c3ce523584a201da914c02b245148ce0508072a46313fc20b522f811a420a916c02b04c201d2915c38d03c548a61308078897f12fc7ff5227a2d6106a90ac037242948961708220a44714442135215a42a201a80bc7e91f8e)))) (q (q (q (ReplayFast.packedGroup 6 0x29ac37380f3210a332a079c4091cf6187c7478e010a023a3435b84930c46395c1c985f9009635249b7841d01ce2344980830501e54dbe46b8903076a47dc1ae8076a3cf39c42048e7b081a376c7434a6b9ce2102473d840d1d0e29ac7008097233314442154a6b9ce2479c74084091cf6103474386e71d1a352404690271d1e1adc9b78ccb1eea3e2408b8a6b07260e448cc536f881241c473d52e184563a3a8f3c4091cf61034743936b1ad51b9e9708e010dce39c48f38d48a6db11fc74046e78dce3a1c2058e7b0c2a221c3738e87081639ec9b5c08d1a9144b662f85e28dcf352402292e11c021b9c8968e7a8dcf4da42fc92e11c0211fc74084ff090e12246268c4b08361f9c62f86e6a6d3207c989c4db0be94b8698992e11cf54c4e04b9313207e39c2989c40d1d0e144471052e18812102c73892e11d0d1b9e83086e71a9144b6896808d262636ca373c6e70d664da4743848b1b66047489684a109fe39ea9b4c12725f5479e20684091d0e39ec896848b1b651b9e2f591c904ce3a3c3738e64a25b0234896936923ce1dfc3b780f902ca05040e4847f1d0d4da61338f74a3cf02348f38e6504aa01d4906800f199601fc0a480e102ea05cc270838d1ec6395a896c08d2259479e08b811b1cca352404691e6a6cf04c4914452f83de14bc2ba45a98b523db29b2d36526ce2db43838bc4a6cf1c1438e8b7aa6cb1c6438b86ff16e1346e6b181211a354bd6877809ea47f34dc0938d84a2f71b340d1489f8a024bd23d5c02b0f552276455889f050222722a6d17b1e690ad612c82150a9a076a159c2b3056a48fa9b1c54b07de0f2a9b0c2b915114d7e2a585e2a6bb039c4394ed382323b4a9adc60524294d6600f93418c16081490a48c990fa4d0448f48c19182232419388dca6af00b47f6535584b605029a9c2b3056208da9a8c20120354d3e35f888ea69b31943f39061024e20129a5c55d22fd414e15982b520a54d260a583d4a68f102401b920fa41e45c291bd2370fd108d615982b104694d161338078a68701bc4b0534180de258a992c03926494cfe088881ea67b039c99dc2011ba9435e86b8dd4a67314cc21c83cca65304a4994533787de499a427c55d0b06213c1f545499e2613a478c453d8a9214f279dd1a51e754cd612d8f74a42300dc9085333906e0a82998c76f10a14cbe42083cea65b1acc25247b38f66319a1a2c1250572090435c8344a5971414965532b8fb6203426247c5823a27821a2c3450f8a1762994c6bf09494c9e3b790228eef1ddc0e4532580523fb2991c7eb23f94a4e3fd8804816f02a405b481188920f3a3bbd2930eee204298cc447079d4b660e487730fd6106285bc02907f642da3d9c7b325b102de0118125057202da068c0d108bd202e2c787e10fd103fe227814b2526046c404880b0ede1ecc98c80fea6431b8c3c7531f89fe139469a44c38c0e130a98ec0cd02c549fe27f927e85cf1404786421386622842075c0eb17362e5c2c18ac08417084c10582e6a63710242095319800e2002944d2891a0613c46845317836608da135c79504d54c561bf85f487530ea415045c18cfa19e42e041d9855e0acc0ec531382ba01fa988cf2f05454c3e1cf82a6a61b113c72250aba15608c2985d30b046106b602181ac868b1ae41c88344a61708dc2fa82450d5e0c62984c24505414c1e12282308c8f191c36c45d78806175a803c56d200d4c162fa847f0906432a981c515235d278635b89e0a603268c43f8423134118c628a8630a5ff05b485652fd89de4aa28aac46322a94bee27484a0843700e4047821aa5f3029481f52f7a5e208c297ac39302f94bce0d8801aa5e30c541344a498b122922977c8b105cd4ba611c905c8437009c10d5037a5d240da976c0e5024202e215ec2bd05cd3f4e7e985d8a5d7112c0a484c6a5d3003c0449196a5cf423c73652e5a39a459e8b38800a5c708fc35f85d8819f06bc0678766a5c3055c40f52df8d7e048c25052dd8aba41fa96dc16d1ff9449e0429127046d4b663f491cca5af00e40479123004e03b487c52d59e021762852c11b01c20ae485252d3871e38da968c6bf105d31d62748461025231d28a4c76f2291278e0a589e303914a560719294819f092c06782368b9b17341a252cf82961322966c409259745dc0c152c989ee38f293ac5f524ea02128f2c605047e4792963c1b10a614b160a4817aa58705c450052c18ede040295fc11b02f94af65d68c9aa577052408052b98ada0faa818c1f51fdf00ac1268fee90931afc81848199032212295bc2051b214ad637285f6820b006405381048b1b11942c652b3855e0acc0ef52b18812102c75152af89fe3ad23d6c025010e1eb2956c1d105fa0d7c15f52ab80720212954c44f2525043e14182791535034e069810ea54f147c5c550b591ea017c4da504f823642d2811c119209d041681181048703180c1c9838120f120be0be87d109491f163e2882ea54b1b942fa52a382764a861289132a4f33f1c93c529f8702176294ec11d093d4a6e0b0808483e706cc0f95299872613d40bc5297802608da94ac12502f906b62b781ac933703840e481190152266a949c14b098d0e061c0828c975b094418a813117590e067e1879e821f0e040878162a5230e4c146528f825213a423087d121694a3601c80271fd90a96041837d0549) (ReplayFast.packedGroup 6 0x3f9e7cf8f590cd61122773ce9d234635a2772d0b31ad13a766b4802d1d3a3b8477290151c3d3b9676884090a0a104c76884091d3a3b8428287e50f6211fc24288a92552374274eced1081213dc20987e720c235a47728e1f01123a72772ced1081213dc20987ef217e1fa47e387e50f621f9c6b48ee523a633a2772d061010e00e47c481171dca374424f92a9115201fc0a4915509b2133c4794ee5810e3e2408b8e93100a22a276fc47f11513b3620492ca9d2f103401b8e5789d6395a01ec7fd227600f2731c1c909e6046407091449c3705749554d658072448c0478fe6915322a46b2474b811e1d2a689c127217933961fe902c9153419c454813d19ca3dbc6b280891c36344c76680370812398c9078ede9cc741f47728ce51a263b3401b8f6f1aca022c74b80891c36398c77388a9027a152c282879d1f8e1fa420d85f90c1a4bd283ecf6f1aca022c74b80891c363394454904d0279344e7b78d6501163a5c0448e1b19ca22a409e907d1aca398c773802d26c506c60d88d12a2f304dc8234e639aca3dbc67288a9027a02240458e1b1d2e18148db81fb211e398a8bbc5511fdd459e0fd91b6a2cb0204020861d054a4c428adc081008a459288cc0810ffa45e283ecee5209b08147c04f858c0a48427c0c60b236d37360fd935a955710245554367803e13dc0728366921f192c2ad48f1847a070a454cd65011a35944878f8111e2027c45483fb0c3e10a2454d1191dca41f467285ff1aca09d47c2904d22323b9483e82051aca22a429b8dcc9f0b4464772907d19ca0814478809f121e09d44f4861f115537368418e6291e3373476f86f511e23e1477386df0d6e456a7c2cd6504aa243e7ba8d6491e34464772907d0c12359413a8dcd1dbe23c435b8ee71f0a398c0fe890f241a0894455841d1141243e6e68edf11e21adc77382551ac923c688c8ee520fa182437a8d65121e3e1473181fd11e21a147ba85df12123ddc455490f8dea373436f88f18dea44647728dcd1dbe110434288f11572243a8adc4f91205446688c8f5d87f23d7288cc08d1ac92e1e0168b86a16f09349064f499e9215b40078047079142be1c9809ea14f1824948507d9d2e35947adc2471eb608c231dc64b0c76112281ec3f9214d37366e68e1b012e3dba7c0c2551dcd3dbe04080170106044411b4dcd9aca02340b290b71f1233940778dcd084e3ce625988b89b9b007c07084851b9a0fb41fc8ecd1dca060c3ab8763120a10e47bd8f390a2a027c7b6868511193ce621588850c3e141c04f4e8f81320202746c5db22b5011e1f1804721a93a1e12291f0880b092c2024e818d0a17ec5cd4e7b8dca1312738c473134539966658f8d1b67332c6d94d499cca3e346658d489ccb1bfc38386f916f136ce3898bd899971c643818cca9a931bfc37b8b7499971c3c5eb464f8dee1c045b742d985b2193c22d4a6789de299a03bcd491b6639ec03b84d31ce101de6d98e7b00ee3a1c8388ccb1c0300dc83e8c669b67352473280771d0e36cc7408c651c024a82732ce8f1d1a01dc7438db31d0231943f3906109d6399435f812b09413a3e03b8e871b663a046328d49005a44dc700c7e720c236cc74080771d0e045c4024db39b6638048598d489caf459c2094db380ee3a1c2428ceb1b65313640090af1dd9312e043920a963f04b489849138a663dea47ccf7b0bc6237621c91188a2302547b740558a0a45dc02a42838bee17cc376863280ef35241418077010e007c665428385064db2268c26707490a0e1418d4909a2144470048c9826a099c8994511811201da268c07709a2021c66544d1824e39ec27f80e106cf11041b342839a92023403b40f3827648d2051c135246901de4648e57014601dc7408d492336399408f828280ef028c4648e571a92045c03b825b02563992051c8c91cae35240798e7b204e188c747842b1ad614447408e0101463a3499a86b71cca1b7c1c8890b11ba3e0448786ff12261bc42688b1f11f211b444740f39a92232472b8c4d189603cc746825f0c2e43442f4847f0d52199479c93350db903ce81e88c91cae03cc8d58e8ea5c30d8c36f40f3a6da03cc35b84fd243b487420b503d8bf2180497048c99a923e242458d491192380409a8db31cca045c23f8e811eea095474686bf26ea1fec81e53759e82431642890b11ffd3ce624384890dda184c0d185e70bde1b2479c48c9a6ea409c7478393218a0fec23f8e8104ea352466580e702ca3dd47c481270472493407788c8a6eb11fc74090c5210a03cc73d91710fde42fc27f8ccb0802039c6a48f89022e05d40a48830a18b4db48628d48a6e71bb430985f4a6e313fc9b850c5a18a39ec27f80f31eea09541288e8d1cca4dc630292310fce4dbe8308848a6d7099c36781a2a18b059413a90271e86109c7478e8d0a160e4c74086b71a9229ac36f83b511b929ae1288f748dcf143c8d740f381e63522141c4851b6503ce1418e87081639ec07984d3808a0234040428381e601143738e8d09a639ec5358e0108fe3a048f38ccb1a92049c31b8e5701ce13fc30290550fce1fa43f790611f863f1c85f8dd50806127c0f18439050643147bd51e7a3ce0fc48fa51e79eb241a47cf4a6b81e6468c6a444d381e64dac1f68831084e134c59040f39ce2102473d936b1ce21034743936d1ce21034743914b23ce)) (q (ReplayFast.packedGroup 6 0x2bec7bf88b918a2313c7038e1f9c3e3ee4356913e9c3f10bc5904e079c3e333a57dcccf01120234703813d1c9a2bec7484e4d87de387e74c8db71d2a023409e80891c0e039c70f8e4d22e1387e6db8e95011a04f40448e0701ce13fc0168c51189e102c4548e1f1c9a106a70fc5f90bfa181c05c809f0dda121c2448ed90bde0f3c2f18571212936de6a78c51189e399c7488db71172111c7704db79a9e00b47338e911c3e04f423f88a907e2333c80a8db71c0d39363f48fc71baa08048478e4c9b6f12146b48db69ccf0f4423f88a91c3e04f46a78e671172111422784eb094e11645c14e6787a2353c0168e1f18a2313c72d84010b32120c2408c6d1f724c6272dc0871a9d38b685f8ed29c3f02346a74e15812e46326e2c7fd22fe46e404185f51e7a178a6b5c6911eda19742f14d5d81323d8a66ec3830be1313621a8458979318542124b4585720012574c8610312194433781e08f0b095486e41c789fe3b548b8407f90621e1403f41c1a61a38b2002c1c7000a0702572cae11ca6387c6634ae195c23adc0fd8d0495c307f41008cd481ff103407f4a2389de052c20692a9189a20240039148943318e47c849b9968a0c745b746458c96191424849a7860e1a5a47ec58115c920d647e883515c615ec57448358b12160c5e44671906a19c247ec58b0afe161457043e1886e006c1f0878491c70b6c16782208dbb094411844d389ee106a19bc11d1e8d03e604b919681432afc98e407381f24484039407d807201f2039cd5d00e63aec85980f880e7337407c80a11d6635740169037011201cc6e281170b2102866ae8cdd09a63aa401b80e50926238c07c802d11723dfc050833711fa48cc07b866b1d8a04d40ca86dd170e027c4d386bf1d8d134e2698d5c91fb03e405084268b2302a400f8e66866f039400f80f9005a3e2c2c88ebb1b8a110405492ed0dc61d6c19b805291c7337400f80f91aba00b44718eb307da02842c88ea91f16371401b8ebb01521e7422087570ec64bb2471ccdd1aba03e489a80f9022e04dc1b38eba825b04b482340f99aba238c5118f891eea00b470a80e311fa337407789b9110e3aa450c80f91b8a04c412a809f1d763b1c36f934e81f33854511802d11c623f466e89b9110e3aa450c8f891eea03e459ec251028128667648d6b1b8a3b042779348937323f40778e1501c6238c01689b90792107450c8ebb09f611044d54a1994463e2409d8f6e937323f466e8e15005a288c21c89b91d9237144cd8a189373385475d84fb087223f466e801f01de038c4718a230c3618547628ab91d8e2cdc7bf83ed083a3aa44df89b9006e162429b80531cb61d5c91690612652027a59bc66b15ef10c422448fda0e2238e7598a23005a38544718ec91b8a33ac50c48e395ee288c7c481171d66385475d84ff1d8a288c07183670882149c66e88ed11c622141df8ab900c623f44808589114d2bde7598a231c2a2bdc66e80e101de2bec43f83ef1d512bde7598a231f1238541fe88b90a0a2bdc58049038dbe240a580c52711c52bde25988e2944738545118eb315ee3aec23f8ec1090a33ac6e24afb803e3b3257bca231d6638545558cdd010e3572555c12706cd289601b8aaa944702346ae4a1988fe3b023b4c50b084902ce05980b10ed102ce49080b314310cfe071890486733f1c3b28742866f08048418e5a86670ccc19b833f06722cf219bc33316020cf457b433386660cdc1978afa906b20d43074a178e0e2f1a194c32906460cec19c8a2486530ca450b833f166d0ca6195832914453b9625d8fdc999735247c68ccb16ed3b868fa8c6c8e8f0eec01b87469dbf039c86b4ed1808a49b481f4e9d80423d5a74dc02907e200fc0354dd19ba2398e0fd8e1f840a01da6e8cce703fa33023a5d1250e9535a60a58e629a931b946a4464f8e06193a0bfc08702fd06b610681ac9337007c4cd4ce989fe4a1a630c5450361179612c85e4820701b408147f3803e48623a1c01f0fe51646096923288f71d3c3ae40b99dca02e423d8f5b1ad2318409e80ef011a21fa05ccd6908f63dfc0168c61027a0f2433584391eb63b9467492330142045c0968137244611246e888a9003e10bc05480b90ec21f545908c671da111ee7ad8d69005a3b946748e9d1d36318409e83ed07f23b447758037040a3b7c770847b1c3e48cc08b812d1ba2007c22090ce88f7318409e8f5b1f0222a476f8ee11d3a3a6c7728ce907f23bac1028d6909f637543ae875b0e9e41ac3f1847b08961d0c23e84391ef614cc2ca85910bf218242ae884d013d1d0e3408685013e143c30f86ed0e86137c1c392c488f73b946748c61027a0fe47758e9d1d3608147ad8dd50eb61f8c76f8ee109f63e044548d6908f61a140469027013d3e06630813d07da3b447728ce918ce1f7c3af8e9d1d360fe457f8eea9dbf3b946748c61027a0fb47688e011dbd3d6e77280e519d13b96630907102793a76630813d1eb635a2733c44118c6455c9764c6389ee434a630cee51d3a399c6748f9f088e318c630803f1eb20fc46e48c6c9dcb3a747338ce91ad20fc445c803f1dc93b9e0438f749dcb0f942178fe69ccf35a47728e1f1d3a011431b8fe31cce3a6c7c08eea9ccf399c7a88e9a9ccf07ec1028e67266e3baa772cd691dce33a47728ee101123e2483ec11706cd3b9e773874b1d39) (ReplayFast.packedGroup 6 0x68a10cc24d035e08647f741df85f60c0c0ef4c318d6e44e2617c1b30461238e4718ca6970f09541188233002e044404243e184aa17ac015912f23de06bc7f7835307c12d7e16d82cf04512c1626c91d895e3038c23e4aad80423b32028c03700a2160479a4a8589ca2d7a52bc2492235291611e8afa9467153c6364a2f81ee3dea334cd390cd202e411d88cfa11e380a334cd39047219a242dd01b219a381a410c60b1c8d19a62ed8e3522663b9c08b813b197a0d9c71e45db811a3dd2202c3170809114e20e842112010fee1fd8a2f14661c0451543fb87f6295c3848a4087f71c0c38d8a4487eb480c1a643e183c20bf4161c6690585086685c81e0813b0fd468a83e11b4a027411c8dc51b32326410c8d97047a08ec6d38d9b170e44cc6cf811702760d9c6d043e187c232641facd15013a08e477343e1813a08e468a8f75011a0f846d38dc51b32027468a8239005a08fc1fd43e1813a08e46e28d99040a012c2bb834d044a365c11d8d9b1a2a44cc1f083f50bd2185404e82391b8a36641a68d971a2a00b411d83fb9b360e946d09133022e0d9c6cf43f5813a37146cc8239069a365c11d8d9b0aee176c3678da90c12216a1f0c5eb06a608ca1a6d1ef035e155c017834c829b06bc1f0409d9a2a114c6cf802d011a01d48d0809d07f632641fa8d9d029a1ff44108da70c2a3bbc7108d9b0956138446790731b4619142068c67089e15d43ed85ef101a39ea467cda51b8a36646d4924d1ad61824342838f16e520862298d9f005a468408b808d00ea02741fd8c9907ea36740a68da51b8a36642e585ff10423dec21c84af1b42233c6d18a85204e10746d48ab90d0a1adc27c92e117852a161fa8d9d08a6367c04e83fb193200b48d081170872233c6d18dc51b3205346d285ff0b96023421590731b522ae434286b717a61aa433b48cf98ce4454832482188a6367c016808d00ea05346d28dc51b3202741fd8c99040a0fd46ce89e9104210ac270885b20e6368c1ea844f029201fc568485b9b4a36a47b6868515d920866e2814d08a6367c016808d00ea02741fd89e9077e46846d28d991932081420e861f1b5249347b68685155a2b4c56d885b0e122bc204ec8cf013a3dfc45c8a851041233e04e85f9117210e47bf853308a6367c90685dd1b4e187c467909b1b52368427086b71b6d02762298d9f029a36946e28d99013a08140fe8c99216e365a04ec4531b3e02747bf84531b3e05346d28dc51b3215cc2ff8da7011a3d0a1fac02d08a6367c0a68da51b8a36641f691d11efe0fd464c820510422a142b985ff1b4e441c112825515192a16229861f1b3d208664c814d1b4a37146cc82051b522ae43428ac313d22c122b9cb0313d22b02024c0490ae60f9a3bcc6150be9114e68a845320ce3262229cdc51b3205346d282191b2e07f488884f71b4213ac23f8da287ff42ec2084219a11e3452106c533104105366e28d99186a30bc6198c3107fe365c41e8d9d1e7232649358d9f081234548168f57082a15343d987ed0fca1fa46d18fe10faa3f1c8ca84531eb607d42dc8219041a16ec144828d1baa454c0f5836b01d211b43a68a850ef205327adc3ff1b2e45dc68a4f579b8a366430291eb1b4d3ce61ff8eeb1b2d3c063338af687ff0ffc68a4e1f8812113c27584c687ff0ffc3c28da691a3095477340478ada011a415d0790d6e139c8ba882a87ff37146cc8e1f1b3a0ffc64c802103f623449ad8d9e91a349cc68a43ff9a2a23441ff8d9e91a334540438dc51b3218141fe8f7511ce18641288da9076a366c1c788d09c3f34541f78f7f11720fbc61a8c311c3d3bae1fe92669b8b3d4468a4d5d9eea4d547c4462787f2189a317c62f0c4e0fb46ae80991b89189e31186269dc308dc983816c9dab13f47fd42a587f20f2a151cdd508da164a105c08100820a8c152820a9da71c8c8c046b18d6204348c54ec786fe20b2331d2c312b1036e331910481ab036c06a43d9a25e155c87184b707b1244e21c891296930ae45a44ec582a22052760c0a91c0d203e200899e8853025c214409d813a203a75dcd491cca2df2759c63f239d3aa627484c69d330fb48734e95805e4aca467d09321360fec79c48c788923dea20bc40b09e2105c7d984c6863b231c18e88ce9d233c048d64b919c1e2e447064acd86fe1bca24dc49b1a42046469949f78d5a3d8241dc11d1a4d126e093883a8933048468c449786fa01f224ac4970936126424a89f6892f2b3456e84971409126e24d89fa9ccf34946c2811d1a6d27fe6438d59040234f247ec9ff11fa292a4ffce6713fa15ec4ff4e678b0616245234e5b809603d2726c70d0df6295a3e3cfaf0f8d2e4627484e51c151f1e3e38b908237046c05c81290246369a68dc4eb1fd1046e05c8e3d023637a200cc115003208da24dcac709362b725e8c32d173129663808a58979b290452186f714892e66386809e972b2e5468d4825904a04f25cbc6790cf61cea3e3c7c7173216145cb4b95823e3e9a5c8cb95172215fc5c948fd949a15f45014835906a2f445e688fd17950c26184900900ba4892703c01f08824bb26eecf410efa299a6dbd093241a045c11c8fd309492bee57d8f6e9a9f127c8f1915522b12bee72d8afb1a9d333e28790c698a31adc6ee4afb999e023409e8afb1d2210246db8e95233e313e01b923695f7))) (q (q (ReplayFast.packedGroup 6 0x40d24c8d0751fad26364c68a5d14de09fc53e498d931a296c1408a62931b09f41438a7082df19ac0b749878112028a4c2c43923f50306822849c8177030400180ba8583122c1c141f188fe0e0a0ebc2fd03ae0b020f7c1ef03e2006a14cc29911c5202e29b880b107d03ae55e8f9d01d526060b1814e927b24f41228251049627fa4bdc237215a14bc2f985f70c3e25c626d89498d5a432a4a0c6ed00b524f6838893d04a2094c12582451ab627fc6a985fd108e35442048039010202140478149082a34ac01487e70fca1dbc3d889411dda355a4a0c0851c360a0c0a4893f9a3204162978105003524f612882451ab1211e01f884680330c5409780189277398c4ff49399cc63af449bc20504023952396c24114890ece1bf83070e5a0eca49ac2d31f4124ce0308299045124ae6f7813c922b04c49a248fd813a047c70b40fb850203ea14ac73505291ede1b487b7062122de05c88b71ab5239616982e104510c46350836906420c4240bcd330d7e34b23fbc25d24ad1f4e33d89f68f270e1c3c9476b8e0e1daa2c8c1210b211e9e20692fc87eb098c1fa46b186921ac23d1c43516091e4e6a48e648ed717e46d9474d803e3ec2398c02121491b6e08c89e285db08ec47240c385da030a32dc5b5157118d6128816c8c57108c2934295852a0ed22eec081031602120dfc66f058d002e00581be8baf11c42398ada8a770b4c7df45298f4611e2281cd1f024235e2109ca070426282a26bc12118c503fe27780fe898718ac28d8d98897b102c26144998c0e01ca1d8c40d07ad0e562fe854c86fb3b641e5437791723dfc21c85331fa6128a1b9c40908f2486c20943558bc609a2165d06109fa1adc24e42ab8932355214dc3870bf20a1c44e428f8d561b82104ce0d09ee382a0dcc37d0105030e32c81b905761e4c06141e78bc23c7a0c9c19320490676181828f075d03ee1b58394818709dc10440af815e030c1d080fb06fe19ec9a9814fa28e0212061c0af04a21cc4763829f06fe1cc406183b7060e053c21084d70846267a0a7c29f208203ee1bf8731018f1ab426d86f2818706747a640af8d5a0a7c1bf873106aa0a6c7dd89af033a062c6d381a11f920e1c37984bb091617b405789930a0614cc2ee86db08fe030c8e180c701f60cb41938a1e81f7027c05c86b70e1a372c53f80fb1479031e5278a83165e2d4c4e740c395ae2a7c575892b122902be14f837f0e620d5414d8fbb135e06740c58da70de60ec417481a11f92053c05785dd0db63e945a78b310186263c48e82cb132d030e23a8b4c815f0aac0618a7313be02bc49b40c383ce19d40638b57166a265458d81d30552030c1b940c7818e2ccc23a897a818f079c33a82a9018e030c23a8b511632074c1b9c3770ed5031e0f38675132225c40e983771036135c3da80c713190aae4a48aa508ea2aa20a7c29f06fe1cc41aa829b1f7626bc0ce818b1b4e17b4379848b09760ec417481a11f9219ec9a983870f4e175c15585dd029e44ac4fb414f8de6369c23f81650f4e122c2ee85df03ce17b425d8255172a135c47e85290a76053a155c387053e1cc41bf83551f920a6c7dd89af034206741d882e90de612ec0c58da709161e9c15585d685971c3419e809e829f053c4c242ab83ce12ec1bf873107620ba40b28fc906aa19ec9a98237213e3ff4009923308fe135c4fb863323ee15dc294853b029e26044c184691315053e1b982ab0cea030c16584bd029e03ec50d846b143914ee1b982ab0cea14ec06187b505961d3440d84bd0f72158c0a7863501f60c441938a4314aa11a451d453b86e60aac33a853b018e1ed4165874d103612f43dc8563029e18d407d8311064e24c229dc9b3124a19ac05a89a88a53079c33a81d3103647e406180c71302074c40b87f70a5215f40dd865b0a75175e11c87d3126624d42bd91c70bf20c9407d809f15f6373c14686110c361e7c7f080b9027a3f0c3f6841b082a1c342eb47d393e6251c55187d3153124ce4958933126b280c057895a926724544fd895315361f4e0f587d292570c941938a050db627f248ac2390bf2027c57d870d051a1e7c7e185d90172177c2ee8ae68f4f1e9c5328a6108ea24ca3d3c7a7122a24ac49f80af13d524ae495893913c924ae49589e70db627b45cf8b9892570c9404f870d08ea24ec36d8940922b29e453a8a7713ba1b6c5e88a7a8f4f074c40b87a7122a24d453c847514e9245632d81bb05760c9448a45038bda1bcc24584bb1326140c540893d08ea29fa281c50315ae46fc5754503930e140c5e589c5165a2d4c52345038a06470452645038b122c5c4dd892b064a03ec04f8dcf0a06186c09e4b17962e11d451e4b178fa6079423a8b24930f2c5c5a38a1f130e2d4e0f287d29327264c5ac847516a5369e1c1848b02d90d5617d83550761369669586051a71368e2ab85e69b4314bc00d46c58c2217ba312c6250d8a178a6cfc327140d367627e8e9120f1366e11b930702da19ca6ccc0970855365e131913c9ad72ef45df870f16d534567cf8445088e3d6401f83f10052120c1f190531b921942653d1e10a7e28ca1f1c67f0cfa0f8a1a6c24f0699326636b825321f617aa5e3c225129914c624084831f720f1c2238c6d0ad614c400b83e6978b2f145e3870f16e130d680f8c6d0a8e06c2619d01f0a8231b20d1c6cf04a6) (ReplayFast.packedGroup 6 0x1abc69740358d5e087c01a8091190529be12790dc94db1aa42484a658902120c62f90ee949b07543b342ef8b3a17ca10fc0350d5e320c01c8a4d043e06bc0428237240e044210fcd2b0c0a34a411e821f1a6e14dc0fe883f144a202c3f387ed0ac23f0c3c58fe10e9e00144678289051a1654177836b0e1e28ce1cb805904e5087e6958d29047a300c204935307fa166410f8a331fad087e01c80850292181420a87e50f621f9c1fe840f1a6613dc10f91fb08720b2c69d86190bea2e2c531c6ed0a3d087e299913f1b3a1b9469d84c90dda34d2108c211043e374c0424a4d8d5e293469c4a6189160d32526c6af006a320c76b802918064d4c5268a5d84a6296e8548a4f84a6068c8ee823304620c5c0da852f0ca217dc243882c949b1abc01a8c831dae25c601c8085022208dc29785f30bee184c4b84a4799d238fa522c5fd1e7d28f631085f29477111c2a78f7a944b17f441f853725a911de2bd847687ff11041ff48218c0a2082357cf510d5e27de10a8f7493c73b647bd46af806a021c35792a3196200d40438cb308121abc207935317c6205c65e8caf0c0a10543f68fe10fce1e2c7e1823f211e279c6568cbb119f14dc0fe89e2902f013c240848318be458a357c035010e32cc467809d0d5e00d40438cb3119e027465b8caf13ee32f430286bf047e122c65c84e523fa1f9c8308fc3102e12724fbc035010e32cc467809d196e2f8c0169353091612342478cb918be0f3c21c89cf82562a12467ccb7119e0944119830f10a23d043fd84d6919f32dc2048caf1962048c8478b87195a32f439686050d7e10543f390611f86128c40bc9130bb1201e01c8e5f00f91fc627284a08f7f07f483b47b589ca12847b593228e3f1d8c3c5905e8d5f2eb465842a78106020400b89a5046e010430e8f2f0bea4c2c15386af02ba4464566453da03e21041e542658102005c9838f6e84b31ffc3b280ba842b09447b7404f8c22475c29e4035806a085412c916d009e099469b404f806a099401b84090f6a099401a804f0e3e11fc699471f88121c7a3dace571a691c7e8cf86c78fca1f5415b4629a05e4d4c2f2825b0c6e010404587fd18ba187420789ce8bcb022c30e91bb22c90e2612d83a484b3099412c8d3886e3113c69a425984b2013c1a0d17f0a5e43fa15bd2691e69096613282591a71085610a82b680a31f943f487d51f8e014215bc2651a510ad61bf8729230109967a8804e820702a40814259a10e013a10ac243009d07768a9814e8383096415a85e50c52085499940c58a7e31b2027c1dd009e031430281c104ca00d2145d2372305099623f8e011c85080e0168551043107060e081dd806a013c700847f1c1d074e1c7828c838300d420481d31d3a1d543ea919503f600840279341242a17e4306847f0382152c6338e40838343bc0e041d3809e074c69583d91be9074e00f8035009e012c9a9840f268227dc2fc860d03a6155c8719107203e1114200854121de178c62186c683a7074c3668e0483a717e49af8076818b27dc01a404f806a099438f804f1a5600840fd8da52429013e6958d391a52007c01791830fce2ffc20487e50faa46543f48fc70fda3f843df8fc30c0a153433a8037268248540278d3703ea07dc10180c50aa206bc7f88a6d03ba34b440b82b7047217640e9881b0f6a0e24145837106811c7e13280350812233c51d8e130e3e17e430080730fe2104c3f287d51e6a15746338a248fe3103c104471f9c1a45b47088021006e102420788070a9a1fb43f287e90aba1fc43ea8fc7232a013c2f985f70c321b94104807308da1adc38f4a3b8042102474e81fb1f8e48543f486052592104a467c8cf143f423c6fa48cf806a09944fb8605119d099601a82651a66287600f8a1b89ee286a132c03504ca00843c28a1d143e38447aa82010eaa3f1c90a87d50fd217e43038f3518ca01cc2ae8a25909a383a50fc0211d3a07ec9a087551f8e48543ea87e90bf2183479a8c651c9215744268e40943b00d41328e0d0f0a38ec010934084cb00d450e8a1f26b2012c20782651be9287e025840f04ca01da50ec40923d618442a58dfd09ee467c3f3906111f1286e0728a2494173dec21c91330bd6045c9964a059dd23a724fbc037246e201a4f6d0d1242645fc76c86a91f3a317c17082d105b612344c049eb84be47a24f2d16b18c900d601a8d2e8a7b14f487a49cfa2320a9c10e8f2f22a61bbc28f8e4a806b3d4401a48fd829205747ff809c806b34bc4e78df91c1207ec61e8c3b1872012c9a9840f13ca38ac11e802d006a389492489e708fe12147b782250802389c54688b909d601bc25388fd13f5279e2cc8483090231b47dc84471ef500d630281fb047a13dc20d87ed0fd23f847e38289051a41446ea836b05e600cc01a49e5939e37e470481fb187a012c9a9840f005a1e141128e290802182c45c8f7f06fa2b0433585431c4e184c63684eb0a462aea4f1c5d9000a0cc414649df858e08ec9b049cf9a5e090c704804b081e273c7148401040a3dfc07780e5129a27a43b349cf939e38944eed07d208d0996132910721ba10024e7c551005e407c6979247043126ce04290ad002e4bda4cbd03702a220f46b68997010526be7008d6c932f40dc2458d7b011e0bf67008c8c858b19bc17e82c4932b0d847a9459d83da16747ce49938c0e)) (q (ReplayFast.packedGroup 6 0x4d4c87183610872362c2278a851dda059c23c41c195060584847803503824d1c64942b7a6e2481c6b341c1806a2a0c204917102c2090c01a8161211e2a0c0e08409056e321c9b8920719110ade3f48fc70eda00d20e0c7e50faa0584847883b03820adc64a483b8fde42fc3f287d50fce418401a8a8309fe058484788dd192a356c79a855d01ce319c6c6907f1b2a227c245883a91bb184487188dd26bd2a0e0b0908f1b0a3bac0b0908f006a4d4c5418243191e3e146aa4a839b0a1504540cc1b1b0e18448718a7fa1ca4d7a53ec50514ed29ee866890494f34d1c01a4a75825248aa265d031236d0586204803502c2000428284130fca1ec42658077155a324c01c808508fe05247768d8a899700d4282840902c2000420987e50f624d4c23f84cb14ea478429f854f1f2e31b253acaad0a0a102420987e50f6232443d389e1890a3202265cd4706e71e9c2428d16838b052437284ca816b094c89e404f87fa0f22000c00102c1002692488a88003419c027803513c22ab423f80010a0a103c6858401089e22e421c8a748003141420484130fca1ec43ea87e70f162ab4016935314f2113c40087a7001200c4000863701de038c1b98439079e22e429985ab016a121464e40b58c0a08f4445896b038a01bc05a892c94f32fdc4f349e1806a01dc83389e094eb038c1b949e18a0a102420987e91f8e474c9a98be513cd013e23f803526a6013c53a89e11e4e45748338d1093c311fc01a9353081e27849a9840f20ce2fec40b49e1809645744f04a75806a11fc9a9804f155a419c539935317fa279a539d35311f1013e03b8a731c02419c0274a7391f23a22510c5a50be527ae0e48ca893c331fc40b404f999a2f9402748f98c2246ec02748cb80423732462d249017122662598f7a904f0e3420d90c125291e263b187308bcb489c3b645c994e601cc1c88afa8423125c0ce41718f1241420b0c1710bca102401a8899042213fc0b08077155a324c04880391ab24dc48d68d670fce1f943d880850292172470d83151b161b1e11b852f256a13222e4c76f1ffe34920b0c5c9006a084427f81710bca102404880390d8e45c43f287b102c2021470d81491aae016c2634161881245c43f790bf0fca1ec404884ff26a634643d381611aad1b1e2e4803907fa00d410884ff113205c42f2840926a646b43f790bf0d8e3e5c042814902b2056c7a58ff701ba049c0ba46c789fe10248d687ef217e1f943d887d50fce1dbc830803926a602140a481610d8e04746a746c79dda348a1bacd1706ea351a0b0c039010a05247cb83fd02be05847a58ff701ba126c0ba45c9806a084427f889902e2179420485c9118a187436391710fce1f943ea87b1104e32044658c911002235e01892749197057404280311ef1209e830811d0f4e2784648822b192d172627f8409081e09d49b891ad014a17243f3876f1f0a02048208017029208dc18783151902040608e81008d8f1b1c41348c5990e2ab469e4211913205c42f2803526a6103c6c28c1b1196323c04880391aaa18141fe850511ae34841088e1b1fee23146c148d7807202140a490551c5a1fba108c0390421232e5568d44913305c42f2803526a6103c6c38c2b1b22352c27f8aad192a00e41fe8899010a386c0ad81591b1a3d2c7fb88c581a2147c8ed42bf85f60afa44cc0351b0e352c5568c9507fa00e427f9353081e349c08e80851132363428f915f23b5226601c808502920ff427f8c2b081205840af8f4b1fee03740ba906b1131230e1288ee691331fac8b84375881213fc8d687e70fde42fc3f287b10ede4dc408e814b25024a641ba4893918a2be40378a2090a7122435745e5a0ce1794429803509fe01dc20488931a223d4466c9371235a339c3f38bad0ede32a442890b12045224e01a84ff00424b32429c5e500ee00d45568d048e6f1cdc8d445e58bca00d427f840908261f9c39bd06114f118a624581408bcb00d42f28737155a2fcc683808b23d2096c30e862919c6342436f86b90c02242a39bc409006a2ab466a8d070c0a48843f287b10faa102401a93530e6e340c3d3844f100232941e980310aba02142f985f702b61864416473797e612243f387630916121c7dc8f7b087229d22f2ccc71d063d447c28e52838f0e3495f417182e2024401a817113d6071c84381708943038c4d143698d521aba12fc25f011617948ad4171806a128447c81711dae308c01a840922e21f943d887e720c213fc9a9803906c2362c52f8eec86c33b5c76c848b0f92399c42942f182924aaa0b8c171038f01dc5568c9282e3103c05284ff0c2243749af81c706361b3c1b0835106b60d8c29388c311fe235c465889302e20da40b488851132033439b8fcf12020bc445341c78c224d7c35984090b9204a422081c68b93322457d85c91a7d23e6468840f11f210047bf88b90aa62bda47cc03509fe102430891710fce41842a588f8894300d453d8d851a8a35543088ed7191e008474e81fb229a1d548db8d830faa183479a84a11b1129ee468803526a6103c3c28c7d044a2b94200802d06fa141428f8aba94f3049c6314a77871a4a5253acca5067f008c19f4a73871a42ba538c553149d1e268b58b5a8d5f46ec7b045cd8252173497d45c9904e45ac74e44a18aba213210fd061023a087c2e484a0843f01b43c44035806a) (q (ReplayFast.packedGroup 6 0x3a720bfc4bb0be617dc30c86e50706283c264413190023632028c7e71b3a0b2c2998984801314f461984008003002424280008017412474e4009a11e3d44833802d07a200040048131160a40dc01a857715ca01440bf8cd51a0e182c01189150016338a0bfc00100122c141e89037006a15dc572817f122a2e1a0bfc8dd236d01462fe8361047a0142005c23b057248ec092879f0f16002c38f4131801200041e88c47206e00d40b381310122331c12f86b51d0504c60048e5307a20004004903702ce00d40bf8cc71d261d6473f813109e639840f4c6dd23e505fe305921080133d44833825503d24d4c582802d000210241e8817f006a45c43f387ed0fd241843b1878b1fc23f1c7aa8009122a10f457d812917ce122c66b848d091e0c4c542443d805a245427f860b03fa48ec0938be9091a123c189849e801300b466d91cb001109560f4906708120f440009037006a45c43f3906126a600b412a8ccd17ca122c0938cc9091a123c8a8831398be41ea12ac3d1000240dc53c41e9960a00041e89037006a071e27f883f0fce049c58d417fa06e0002028cbad14f500265d68b19017100068478051001205fc0e38f5107a242cc01a800120ce32720e3cf5107a205fc0048c371b86071c025935300a2103c40b41c7a6a605fc0e3809104be32aa0e3c00902fe10f46e1417f8626071c12a8001036e00dc03683bb01524844326801f0bfa1d5c3aa87490faa3cd40f4852b02fd00060b283d100021ad62fe921086273d4400481c719d6014423f906719ad09567a881c70012014412a8ceb08fe3afa12ac8d1001201440e3935307a2103c23f881717ce35a462c41c780a20f4485980348013423c02883130812071c30284150fde42fc1e880352422002435a9067005a492412a46b587a200d40b092470d6a339453e8dce8d6b29f464f4009838e0c4c02884090c0a10543f3876f07a200d40e486b5005a11fc00446b58c0a1ad21ecc20523c9071e1e88313006a01440e38747248e0f6405c838d00a2491c05c803707a200d4070864d024a1d6c835850502f91d1e1e881c7062600041e884d1a09a00d20e3c3d1062600d402881c709a2491c1ec80b9195633946f9860b0e8d134601681c707a20c4c01a80510002182c268876d1b691e363f68fe124762312268c31307a20004016803500a2134446882548e8f141441346dda18229da12ac60b0aee103c8b18c9b193e14cc0fe82ed0f1a48ea0e3c31307a200d4028825507b2491c05c840901c614145b181c684ab0f44189803500a2000436e834d20ce095236ec02d00a213445c346b581c6141482a90c1038d0d36279834d03911a964c380b88ac710045604313a166014212ac47f1a1901460288ad715cd01461e88ad702ce00d40288255062617f435a8361a4223352189c25515ae014418986b51b790c4e12a83d115ae4d4c01a80510d6a335475c8c571ad20d842b18eb484ab0f4456b8167006a014412a908f107e1fb47f087e70f16172c30582750aee2b9454c9211198e338c11e853700460944352425584ea0f4456b8167006a01441898de9194a00dc3268fc70fd2264c6f5936b04a90c4e84783d115ae4d4c01a80510626331c7418c491ad20d8473f85638872278a189c3d115ae059c2bb827500a22b94036802d0ac6094401180a907a208c418981a9002e14bc3a380850be617dc6838613018d158e1e881670aee09d4572860b006a050489b80b915362a621a6cba123e509566e58dbd005a0d3412a85631b6242a41128ae513bd158e01682552152152c1e78f650bd603dc879405180a2158c35ac08b1ab9158e7e08051a11e0142139c12b06cd06ae09a922882ff06ac40d856280a32c14139817f1b5601446e1916d193a230c34fcafb0e5a2ab2028c27302fe36ac0118b0500a210f64688c9c80a330dc9a98201242a17e40288f6518ca3b646df4273960a0f448da87e720c21a7c36e817f04e636d452d8035151a230c6d64273804a46d43f68fe10fce1e2c3b18fc30c160f440fe8b19155200d427f8127163a08f429b8a250d7a2914405927b051a0a2400286b50b8a19d42b0843d06d60aa413987990f5d2c7646180b89637110493d4aa9a36a1f9c8308a5ba262045c63146dda6b246d43f68fe10fce1e2c7e1860b14b632ac64d823d0a6e008c0fe88cf0386327c0d486dc94b746d43f3876f21891a7e5828a5b0d3e2aa252dd35326b246d43f3878b0ec615dc1e8802d16362f8464d81fd1632327c1338a5a9633008c095823b0572002c58c4b1ba36a1f9c3b78851061e09541194b1984760ae482f4b17826a4d12582c3d115ae059a0bfc4090961019e01c809b005a0ff40bf80668cdb19b47bd44b189ee12c426b4af98136420a575c08921052b9e3ac8b3d1dcd2b5e04489871edd2ab635f8a24955300940438eef21452a8e2048e56953f182c3b6c1fd24921db405c4a9b8f423f847e387ed107e3a0c7aa8d06953348ec8f28e828edb1db491d4a8d89fe2122541c23d047602e253dc83f22da1f9c3f68ce31f861e2c7f088ce91bb17f43058eb8909b182c455483b8d7e12723b6d00d20a90d8601b801f01c229ec32641c184ee2c720b3c161006a423c54181c10486059a15bc6211099059e7758d591dd610240b382b71b21059e20491710fd21f643f287b10fce41847758c2309fe) (ReplayFast.packedGroup 6 0x181c69e8d4d22fe14442ce90ee820300040558101190a00dc0ff8d4508fe4b946a34101800202ac0ff8d4508fe351c0608091205634f40a4860b020107fe00080ab01820f441548d4703fe29e4156ce1926b234f20ffc40907a200040558c85055a00d48b887e709fe0aa46a38c07180a07fc2458d16855b000405582a9224a351a154c0ab000231943f287d50552319c64242a9815600041548d4d18ca1fbc85f83d1224200d404880391a7a02140a4812725310aa663287e50faa319c0558001190a184c63287e50f621394204843c815702ac06084091eaa1d543ea83d70aba3f1c3f4916d006e00048cf82a922fe0ab2154c0c101563d547e387e905e2012c1e885770812467c3aa87d518ce46541eb855d22da080401b8001044a0aa4156c13108fe361a154c2a905590bc630390208553103c2bb8613055217bc3058940855b363c23f8d888553184c2b1424588822bc20e3c39b1f6e49f448040ab81820f440e380ab0aee00a49a9821f9f2e29744b841ffa0c24a7421c8ed90f91071e0e3840909ee104c3f287d5015600040ff821f1922122c2588c80843f1024227934b07a507fe05580c1038e13dc00083d1081e15dc2008bdd09264d4c64382250c1607f455d8ac10c26325c28e8ed90d0a0f1c55c8ac2838f071c1e8840f018215dc20080010156323c5ee935308fe120c2408c9108b213ac2278b83094e317c1e341c781560244060800108120f440e385f90c16355423f85f51aae016c37284eb098a3ecc98d41c780020f4489080350a0a106c3f287b1038e355423f84851aae1e9c68c41c787a200d400080c10a0a106c01487ed1fc21f9c3b193530aee07f491d81c703fe306c52e8d6283ff11fc24284830902307c6918c5f0f9210e419f41c785e204062758e1f1f66106a055c0010156040464a8091018200046ad91b50fca1ec43f6874f03fa182c2bb8409081e13dc0ff858f0aba071a0ffc0c10a7214d40008d5b0c1646d43f68fe103fa0f4420487e50f6213dc0ff8035247602e43ea87e7185230942bb840f0776071c2ae852f07a608dc2268315043e349a0ffd02b224a05248b08d8c838f4aac0a482830bee49c46c641018156071c060883f0fce13dc3b7857700020f440488625006a4dbc64482451d0e08cc8558c81061e052408041c7818220fc3f6874f0bfa14dc0ff80ab0002071c6438001018220fc3f381c70d3e1dbc2bb840f07a200a401c91210551071e2fe8537107e1f9c7e187ed1fc21e2c20481fd047a071c6ce88cf10160a24146856106d628ca154d2ab006a05241548d571c3624fc14142a989fe20fc3f287b10bfa15dc20483d11d52132422586e50bee1574297880b127a08c2055c0ab00020aa40488c8e855300041e8809104ca11fc04a8c91006a33ac4f041ff83fe1a1c2ca40ab818200041e880ab190e356c6aa883f0fca1ec423f82a91aad02ae06080010156361c06080010156325430583d108fe3634275841b0fca1ec4154d121255600d40a48eec815707f4305883f0a6e08f4512880b0fce1fb433a855f1f861e2c7f0874f119e175400285950b8e0aa432b86850ea6113421d80ab05591abe30b8249221608c4909917b0cca14bc0da86ae8ad315a411846af84660da466e4625812a1aba2b4c52f0be505861c2808481830f4406081611c32000431285691b151abe40a900322761ff40a880171b35189631280c107a238640b045699d2e15a2312c569006e03041e8816126a600045518c1f074d15a606083d102c24d4c000809117ba0e9c6494417841e08740ee43619f2e0e9a135c26b10650c4e04a826484ab4bfc2fa41c586421eda0c7c66f089103b67cb80c587920f2c22380c481830f440b08001018234f48908c87006e008450d8d55154611fc6ab40c187a2058400080c100ee07146c280ed08fe362a076c001038a36146108c2307a212ec22784eb0dba324c01480392056023c8918d6502aa457c07688f300ca14640c78fb71b2620b446a88f70e0623ea0e2c001081213dc20987e50fd21ec47e38e9d192644948158d8b02924582060c3d102c2000489080c1038a29cc12a847f000232444658d8c84ab00042048747192a113c27591ad0fca1f543d883d30aba05fa0e2cc05190a23e46a586050f6611fc6a340c187a20584890800108121c7c0e28255062618442a585e30d66105c6478c9709ee11040608360882f102474e87550faa445c1eb43138002102418986051196323c64b924305971f9c22082ca84ab105c30c907f04aa46ec2b48489090e4d4c18986af1f721b242f14417800210246c18a051921095600088cb045632420e2c001081e12ec0e2851d1dca105c12a86110c4a183464b8747889e1b72312c4bb00020f443128c8f089e11045d58edd174518969138e9c882f000430288cb192e113c551803114be105a0e2c619038a4d4c12a854b0bc646ec45886250d921b3c2cc8651086212341e7904b252d07162048605089e13ac55191cd00621f943d881c48e3f0f440b080010812351427b84130fca1fa43ea87b11f8e1c7c6a3912523a6321238fcc671c3e32140a4902a8dbb102474e908b232907162fa81c501091ad63d892748a57112c73d443d807249d21b0c60d1fb50c4e0008409192a36340fd8e9d004248543aa860d0faa365496e83d684ab00046c38c9513ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334c0fe8cc483a72e1c1e880d784ce08d2053c0d707a2029c30a820b0bc6074c4bd85f5022205b4042848d0582003c364881083a7082c0e9421b802a0452105c61523760f442fa829d0436082c30a85f523764d4c4bd8227a11a05b2105c6150bea094c105421b812e130c8cc882c841717a436792511db2122c15782b1059a04fc1db836483a7094c7af40a78002354c6be8d79014e350c0fe820b043632347aa87570eba1d8c3c58fe104a63dbc09e80a505da2c64299800f0026074c87e91268437082c1e8825312e1082e0008d7d1aa6350c0fe8d791822304c105813d02560ae410d822513de2a240a282c7211a444a10dc02921520b1c50388af011e051a105c0011822304c1e8820b0bd61b54527420b9822304c53840a7800235e46be8d5307a2155c87184390416098c09e812b014e323400f820520321d5c3ae90611fc243640e9c5e3239217e40e98d80814f35e409590e3086210e42ab8c11014e112469880e309f6199c1c691c9105e1aec6c0420ba20e0a2c20041d99cc63abc1008e5081fb0b3416b822903b1035e11c800107a203f4105935323d2024406b8d7f0132188c3fe822681af45fc06b867d13d9082e00090f123d235fc6138c2b0132188c10540fd9f7a03f411c800104360adc75885db1ab50ade10d823900020adc7ba808d1e363c4473e801f20322a0c11991f10eae0c3c9988de4856f086c11c800107a235fc6a58d911b0e22dc010901912f61d5c8f8830f0ede2144693421b84720f4410d823526a600046a98c091ebe3b64154ce011aad086e11c800107a208d411c821b0c2a15a210dc239182630446a1823b027a08c40098a5c81fb3ef400083d104720adc15480fd0436176c64342b784720adc7ba8ee7011a33fa15bcd7f20e23252154c239046a08e415486151ebe086c2f485f50aa6150c14e8c8517b60da411d925119110aa66468c131822350c014823b14ba04f211ac235170e3e5c1188a4f23e2005c297863d0c72124404284db0bed086e049821b0f0d0a7616d910c85170a2c7738d7e851700bc87190a915ed086e30a8e210bea3cf42f440fd99a63b9c6a940c18c1a3c92055ccd50c163412053d2d70c824b5c89286431ff21242000c0ab04860002004c02f0011000610d840f0002029c0608165015603f40808167814a3dba07ed2070155029e23f80c1000203f428283d102ca059c2bb80ab081e029c6478401006e41346aa91071b0e2a8c2fe83951b06157415b852716020a2c5c540a78182000407e850507a205940b380ab012235548f9821b02021f9c3b78165014d0a2e14e8abb0afa160c5c485a9171907fe20080a511cd03f620487370181029e0138039035e006c05380911c3626c495592070ece34840a487cd01fa1dea080c0910072009c0d792ab240e1d9c00d80d30ef5030606082430155030608081ff07a2103c06080ab009600bc0008c4f23064d4c604800883ff02ac00081ff251a2f6a0ffc0c107a200d40558001081e44840178bdd0011040606080ab203e0f4420793530516012c0808f830a8207fa145d35307a200d4055800113620dca0ffc6110e4903060608037067e00040ff8a1d051635520ffc0ab0a8200049a98a1d1501030619f83d1006a02ac0008409073607fc21d860524861f9c3b7843b0c0a07fc06082a8887715049a98373018218448718bdd14fd0dd623688e8867f000419f83751b0a4d646aa437581560f44207804b0802441c01b800106ea10ec6ac9237107d10ee1e880ab081e012c200910706ea0004302854d0aba10ec3d982831b1510ee1e880ab081e012c200910706ea10248c187e50faa46543f48fc7040a3754302854d0fce41842ae80ab081e13dc3d9846710760a0c90388a886eb00046c893591ab50cfe00083d1006a02ac0ff833f06ea0e6e9a9839a867f0f4401a80ab00024d4c19f839b98124b5c6434375800202ac1e8803503fe102430284150fce44847e190610c0a00bc207840109ee481c64492e3267220ea19fc3d1006a02ac000840f26a60dcc8838401067e308c96b433f800202ac1e8803526a60dcc8da9045067d0dce64a8c2b25ad0cfe20791070aae438c2008439067e1acc2f185eb0c26098c1b986bb18164b5a1b9cc2d25ad0cfe27b849c855b139424e41ff9836305c0ff42a9835e481c11b8c89061e1afc09588510f6a32042458c90843726c405541ffa5ae323a082c45f035e0352080c001192a380423f8d8c81830ff410d401180222112055c0ab000204146428037018204046a5883f0fd23f1c32681fe820b02ac00080910552351c06081011a9620fc3f38577081e041468b815d13650416014803901221dbc1e892ab0292041414142a983fe030400080ab0202352c41f87e50f620aa41b98d44855302ac00080c10202352c41f87e503fe024469e84f309761ec43f390610aee10241e8846106ea4aac69f8149062a1b1a0ffc0c1000202ac1e88035224232140ff82ad1a8d07fe00080ab018204046a585fd22421ecc6424101800202ac6038c05018207fc6a281010bf2181c5328d4c82030f440808035000202ac19f8d4709e6179400080ab0182321419f8d470552182c0488d3c867f000405581ff08fe3512154c00101560f44080803503fe3514279841b0fca1ec41b94101800202ac0ff8d4501820f4408085f90c16) (ReplayFast.packedGroup 6 0x46c46c984f101ca2c8c5ad42f183764d4c024928b04ba11fc24184811276362c62f91b11b1e406c8b582f086e711fc2a2425d8c2e46ec8bf857118da154c87a41bb809206ec64281bb1a8a01340dd8d410092137420584e504ba34f463283730fda1f943f48077044a398c26444dd837601346a080491a8e3b441fa8d46899313243a787b11f8e15a21bec40b1fbe104a1b9c40b008a15b436283eb0dca112c8c28412852313741f541bb852206ec1be837309d601241488c8f040215dc1b981bb0a5608946aa860b23e61fb43f4874f1f8e1554264452b89764d4c30b881f049317d41c2824910590df64258d8486e70a446c1804903763b441fa8d8285230df4272840b052206ec022804918ca1f943d883730ac215b429586c48ac331943f48fc71276406a1b9c61706e6207a1bec04903760df42b0884b1da2362a2b0c617200a17d440f84db1b150df614881bb04020df42b0840b09ca31943f687e50fd21d3c3d88fc7009215dc1128569099114ae29583ea8ad3207c2aa85f906e5158602481bb05220df42b08ed11fc915860dd8049052208041be8577044a1324768855f8402355c30591f30fda1fa43a78fc70aab011440f91ff0f460fac567855d054513260528831114e133c28f437d8402011430b900306fa207c2fa83850292136c4168d35263e1fdc45481291dbd0a460dd80490522212c6494291837601241488c911da20fd630b9368852315dc0dd8045009212ec2728291190e08940fe860b07ea184c64b851d0d0a2aec56d865b08822b1a1fad1fd0fca1ec427282fd881649d2148c4e504bb102c30b881f06e620343f580ca84931fdc113c617237617d41248233044e442a0ddc049009a35bc64581bb04ba35c427b804d191635449b98d7702e200c4936808084bb01240268c8b1aa207ec12e8d730c224d7c35984e518ca1f9c3f490611f8e12743f880b11ba90976272840b009201346458d5103f615dc305821f23e6089401887ed0fca1d3c3d892750c2635dc04080a5043b12ec040808523fe05240aa818b099220b455785f70e060fd20ddc04d1ade4d4c10e8d711c3200d427f862d1c32185c2fa804d181e3b6486884db0472097404182910375087630b85f50dca4d4c25d840b09ca0df46b982fd006a104c3f287b10992052c10e8d1c86fb13942058617043e00c41b4cc65044702141b487e4843f27947b34049843e4d4c1be821f07ee02447cf83f1108e01242188222843f4d4c76b821e8a9b35f43428d808a8b295c20443a987ee0ea229cc4dd0bed14d6071847886fb00a41f883e306f906ee0268d5f1aee0e446b78129052606ec24585f50286133451541bb9aee0e446b786bb0a4635c45b78aaf0b9a17840dd8b688a2311041e844998c16126221dc7a307d5102630b824904660e0c2fa43f58aba164a111cf951d36088c169845a87a3139485d91fc87530fc4840806900923d3a1d3c7e720c20ab21a0c25b192502fe01182b905da4c8405f400d9ed60032053ccf9024e32d2026c04d0682029a10ec617049243fc8dd8233002e06cc2fa80850706374c10e83a8809b01349a983d10d5e0d06843804c85fb46ec1d340b58c2e17d41a091b10bc620b42568385079e003c042404d816a423c1fa8001009a0bf42428d1e85fb000402682fd1a6235ec6088d53016a052c0e481191e821df4204843a85fb00046bd800105fa000405a8c1118264b5a05ac0b5009911360408253225107c62448fad218502d600080b507ae354a005c037001502d605a81f107af4a8c5c341f18002350c6468c11004223e423f8d7d1af6406420687550faa0f5c2ae85f70be6184c0f891ed070a42b205ac8d100020f4460888f912e2094c0d180b523ba30bc8f6843d9f3a17da21dd2991b0110268d886130a8a155439243f588fe01321cac0d508bd0da63d8837286cb04d409e4179872614040bc404d814e1844000804d06ca35e2026c04d014e18441b2c54b1ef610c41ca404d86ca01341b480011aa6350c6468d1f03f60e6e054885a809b0da40538365009a029c308848d072b152c9af91bd1ef5013600089970002323401b8d430046354c0fd8611014a34c409380e1009a1d6c835889f1b024d7c3678f6e86e7052495284c886d3029c308935f1e02438a1b2ced7014d0d0630b85f5237645fc76c908d053a16747ce882d05c20b442888980867f155c87183f523de093c2f385eb0d56184c84b42b7872614045b540a78b96029a10fc029043d096e49d81fd190909163b1878b163104c63c181e2820713ec07181270d0a227c15b8244814f029c08181310132188c7478083001e0cfc03a91a10856096c0c2810b02810cfe74780310132020c0488d87192a007c07284411c021e746c687571c3205743b18d39120a349a098c0011ea235fa081c0a7020604c4160c08d13ed0ade3ec87808263040c6ad8d911b0e41c464a801f20321d5c3aa87630faa00dc0988ec10916349a081c0011afe3c6c7888eb1005a419c67f8205003e40643ab87630f16040c05c8b19211e39f2081c00119fe007c01b83bb130e38d40938251175a040c6f242b18ee23ffa105cdd115f50766158813c82d707641058cfc82d305ac0b48aae856317249698e0a83a713ec0738998814f029c1e88340814f074c05342af811a43b2145ca0113fa1614501420b83b2)) (q (ReplayFast.packedGroup 6 0x141476f404d809a0a0a10ccf97029d085e1f78530805700ac10c4049809229bc02641e184fe22ea026c049009a093c366833e809b01242ab802f049e013441b81e0809b0124530804c838f0b54171822883832e047388b9a809b155402483e10586093c0e08555009200bc0268f830dae085a026c049220e438c02682c3049e07047cc81c704c6177c84b86a71f0635dc0308234838f01240e082c31b46441c8718f8300c23b7428e8fdd038d07062aa84f50091043e08781c1155d13d60179102831f063c00844f1806a388a127c049049e15542f542e79ae213c46b642c3809215541278049058612146cb82e718c217ac9a986d285cf0b7c320904b23dd02ae055850909ea0b9c718444d8e221132055c0ab0a9238da27ac4f509ce38ba284c50919d213c471c458b972213cc95745699212243437b890a8ac32f045df86fd16d515562ab8048804f009c1d7902521f113f63a28a630e7908d611a84fd0e321c1c488452b903a04f227ec9090e06243226ec93524a5126621b83e485870cfc0244217842e0b0c0f0444d8e2e1c745bc41bb8376207a1ebc3d7145a280413e8a1487af0f5c140827f13e90f5e4f8828714250dce6b5837317861c645b743738e261c443858b6c869b1c743828b7c866b1be43888b7086570cac19a8b4a86532c44587870f15f90c865e68e4d14b2295218ecbc50c9e2f0c37e8b6c851719fc942426784ce26e45aa426784ce0cc41938b4a84cf2ccc1908b3a84bf161c2c28ada846b236446d86ff11bd07c6460831d06420cc445f41e1835e093c0f041bb870a17d20aac3291422367c50440d7a6ca3e3c5de870316d5030614580c10b162922060ca510b0e292a05acd491d76332c3b5870b16f502ae93f8a46809307c41a680d7016a0f5c425825f016a05549b580ab009206ec0b58225008a23249ab80c1089a148c11a83bf01de3f747b689530bae2b1a12fc0b5175a055211aca2f1be23dea0ddc0b526a606ec060837283e30f5c05a4103877e2b02055c0b507ae02d402680ab02aa099c0818e6d03e2437403b41f1a6d639d427e8c4504ce4d4c76a87e720c21dbc0168a0b162e245476c80351b5e07247374103909602ac03b80b502aa4dac9a9804904be126408180c1198e232465681270a223322081c0b502aa23249a9825f01564dac02481031ca62b947428dfd0a12405c5ad4103a6a6055406080b502aa4dac46485230156040c03b935304be126402482252516099c20d87e703e2398c5478231002608cc087934506922aba0f8d06126a639546fa8d691b564234505410389fa13fc70240ab83e202d49a9815504ce02ac0818234897b1fa47e3933c83e34d4c0aa80c10155040e2438611237607c2060c0b5090e1224133802d21524a2c62f88c6815702d40aa936b04ce012402680c1015633bc6788cf70206437467941038c0e47f401687e7162e24543b7803503923282055c049016a055406083731096040c68180ab005a2c5c48a8cb725b23292081c049016a05549b5884b06e60894060928904ce00b489990a9162e245408b852301de1a440818c65150a1f9c3b784bd099207f42eb8952899332bc0e48c9c897b27ac65d410399ae342c68781031971030605a815504ce437406080d7816a035c0aa449f9e0635a46ec43f59d4633ac6dc40c1816a05549b5804906e6212c112802d162e148c7ee83f501822b84204d0f708350fd60168915162e4dac425826708120fd2226c02d04ce42a457b88b8881307ec6749133022e00b48548f75157606443488953081247cc3f390610bae127a204c4090bae2a12204c5911bd90fd60168915162e4dac425837304ce01cc6749133022e00b485483a704023b543f387e920c23f1c348849f0bae4cea1d3cebd1c2233ac6e04373a6d610221a6c78501690cb61d38c64864b22ac5498aa700de2804192831f065a2a845588aef05f62652178c2f1155d09767318e1082ab2e1c05a40c18932030475b40b5816a05546a14249870a4602113d2bb0109055605a804d02aa35b20b8c6f50a39055642580b502aa30446098c99016a04f40248c8d1afa08040aa84851a3e01140b88225010a047c124903e82ab01241138225016a05ac12e844d04b6055428180a51da2184c6c080451af235ec273851d21be27ea178cadd0dfa2b7a0aac0a503463b440aa425d816a04f46bc804504ba347c09180851ede092605a813d1aa60124052818b030227d4124838f0c263602124ca01010a27c40c5824882ab207c2fa815510590976024825b808a40fc87e80a484930a044fa4227a6a6185c02283f5049202120ddd353044d02d602680b51a82212c0dd80b50092321403b825b1276301c9a9847f090612046a38c5f236213746a6425ba6a609740dd421d9cc621320b8d35304b902d6024804d016a322c4258049016a06ec0b88225190e324c12d847f192212146408bdd26a60114241848118be46c464b84f10816182c1a684bd19061fb43f2874f0f6208720b8c373037502d60dd935311f20bc402681bb1ae6080460793530092121423f8483090234746b880b518be102c6a882252362182c6bb84bd09e235a43f687e502e200d43a787b100620872178c84b009206ec178928b26a6097424184811276132462f91b10a56151627591108a5701cc26ed0f7097913269a98d5918be) (ReplayFast.packedGroup 6 0x7461fe85c10b7e47ec2e1856f0cc20c349778694827703b402e854f0072033428f80d101e20c3457b8ad2819b0334042405d80ba4212076c02907fa4c9407683fd005200e4035851f02763b74510899e82770ff4014803900d60bbc1e6412d825a0ff404788e6825b3bac1fe8029025a0f2402b8d151dba0ff401483c9007204ec0519325088a3f5c2a7853f092615dc0e88b9b04c2210c3fc8b0304d20c6c6b68d811826113c368865116862ed434d925e84c335845a041d187fa00a49928679018904ee17f82c500d504b60968e2f07fa015c098c51f09de2e2a096c05709c6147c1fe8b8a814708f46a1405780ae04c475f82611d7a028c6ab813b21663afc75a8ebd027617f427b81d1035622a4805906125be04b46df41d199ae089449c8ac115b2100490091348277335c2fe8e0f02761414073841b0fce1fa43b18fc72676395492388a919ae383c07380ef024a193444589bd125a001c03784b50e9a25ac19d89d2827717f42c58cd709fa383a051cebf1d7a17f46ab813b2262026c7c580a3022e3dd475a88a904721afc1bb83f125620ffa09dcebf1d7a17f470780011d460fc47cf81d10276491c4548505024a2e2c2598a3683a300048f38ea28277000475183f10bfa177a098c28300ae04ec130813109622bac793860b01120742258c1311b1906ee022828a826304ec0988aeb037512662b98f7e837704c402b82830276098411281bb0bd2181456084010c0a2b040168987115208fc1928a9307bf08b4089c5f50be618d41ef8113003506ee11286051a1624e404488aa8263015c00081311ae204ec02285f5051606ec416428b8ece481c2fa80850ef61bac87e831882630a0c1308057027604c43028d8b0bd208945608d8f1922351c11e853715262b8c13483bf230e3f942af428380ae000409d82610506026c7ba828b1e0a01a47ac81d523cd0a2e04d8f750c0a093404d80a3163e29a400091e71df6375c00e84b08507015c09d826105060a2a1d2c3f1007e1262141c0010e9631c4141428ba3ce04c209dc28b04c2015c09d8e431e4e419c2f1413b80ae0a2c130813b0bcd074611285e9115506767bf88b921ce14b4834413ba0ce04ec1d28cb9040a18142f58d1b248e22a411f88a9197203bc2ed80e50a6225640378b5f03a206744c445eb840a181420443a5806a32e41028605044a37fc11e8a9304a222a499f83248277419c84782250bd21414016860508361fb47f091e515b222a428f83a5027608e414680ef0cc517a649b81fd199117369458045005a4d4c7bf88b91b9219ac2e6855a8bcf0a2c02b800104c23c0c2f28d0b1c8218148db908f1cc517961f8803f23ce126624c88228bc74134686428b9b1a015c1458261014a181481f81fe8517015c1308131007e0fc41f38571051600a430293530ad6173629e85cc8ad700a44c8450987de3d22130c0570002142413085e118de31c44f3450984c214242b58056800b4b8c8b780048bc30fbc45c83ef008d15ae81b80670aaa00042b543ff89ee0ffa2aac02d07de0acc2aa456b9df633c42c88dd6829b00bc0a6450980ae0984284856b00023a8c62c9353042d177e2c592a68ad74d4c2b580011d45176e65c80ef01ca222a2eac0ef01c6222a2e6c51f1a362e2a2c9c51f1a3623fa284c26100ae14249a983e10b26171e94582168b2700d40008f050c0a33c48db81f503f645dc73743e187fa0f82284c05704c2419c9a980010a1215ac7824509a6a614242b5c3ef0aab22e47bf804507ce15ac590854981ee05ba284c001006a3bec27f8cf10c0a13f628f80e7094703bc4de426180ae20f4098c0011ae1015e02b813104c235ea1f0c02d010e201a130cc7918ee279a098c0571e2e35ec56b81308323455c25141319e1a3ab4718906719f6064445486bf071a04a413081311cf109862a88153087213ec073882e826320f4779803702520e34098905083233ab48338261032239e2130ccfb1c623c342a882610a3e039c07784fb0ba50646786906719f608f47188f1907c2147c27d80e704a23dd4899819112d10f8645c8bad049f17d43758df0804f125c0134057849e3ab478a8d7b25463c5c454823f0bfe42cc718838d20ce33ec1028056849f0f847568f171e2a17fc27e88a9047e093c73c8f9303fa14dc5718b13044a1424134424f98f231dc1278d7a851f1b845599012849f427483181af049a0a3c355863d049d142677386a903ce2acc7bd44fda40e3c5473c8ead03fa08f42ff8d7b20ce13f21f0cf0d1d5a3c5c78a85ff1e320f8445486bf0a1239e40fe853715de2f3c0eb8b488a133c641f08f0d1d5a3c5c78a85ff115208fc35f8b15049a35ea1f0c3e10a12147a1f0c3e1211e35ea298ca93228225aa1f0c3e10a13261c6bd43e19af63c5c78a8e791d5a07f411e85ff07c213f611284f584a22a4a1f0cf151cf207f478b823d0bfe38c478b8f151cf214dc78684fb176e2c3456c85b1171613f403083591f110cd62a985e285370cd450b8b6e84fb000466840d7a6ca035c13e871b0e122f5213ec0d726ca2ddc3808b7283c3227413e829b03c109f646c827d117903ae2bb80ea869b055c47e42a79f2e0a9a19fc71106990cd638983348587410c312416f8cfe05ba14ac303126508669a9821881870cec0614283a51a4b5a131c35b0529093e0178ae8846b))) (q (q (ReplayFast.packedGroup 6 0xef2053c605239a1f9c8308551014e18148e687e50f6213ac0008c0d181e102c062817f007a169c1d581e0818b181406291cd0fca1ec42758001181a303c205818d035a15040bf9207051617d412a85a700822a7437782bd1fb103168e687e709d621b44378bb7234a173c220832c814f3f444348867172610e479d85cf0559028e00580570376028a03fd15f00fd028e200802f0c0a00046458d73040a13ac4738ac11716067c472918f1346117c5cd806988da2e12015ce630681002e01590670015009e1fb91e68017002c02b802b00d2009c73e8e3519fe07ec8ae84ef1dee029c67f8e3501ce39f40fd8dd50eae1dbc0e480a2814f33fc71a80e70a3e01142aa8f1b044a031455d8953014e2b541df80631e620fac42b8ad2814f14cc12f924f1ef5009e71a80a702063bdc0139247027a03fc6258de4804f040c77b8e35089e13bc016851f010e00e4773922d01a204f41c6802716cd040e9a98c7b1eb20fc47cf8559020621842418448820710bc8d340a79c6a33fc0538e011ded02fe07086da814f4cdc78d820509de039c6ea87570eb61d8c83580a71e22491c53b813c814f039c00f8441120a29dc6f29367017101a6015800b00ae029c8988b1f013629a408b81351bca01a4788813d01523bdc57c8e7d017e019c78d40bf881a00b40fe82450fae1fd422784e308820f4c23b80be814f00ac0058f1d00ae33fc0538e7d03f6040c77b811398ce1f7c3af87a4820700ec78885e119fe39f40fd822509c602244188f89030a229a053caeb0055028e2428de4805735fc005c00b014600ac8478102805700ac0538aeb01450416044903e814f029c015803b1b01029e02b802b014e04146bc8c8d09c60394089413b85623b02089c04523fe40fc40f81871379041600580a7014635f40179207027a08fc08282051af21afc2008b9d158215cc84e918f0f8d041602b800b014e028c0178ced0802113c0828b84814700ac00580a315ae040e2ff8d7c8147029c005802b014607440168113130e04f4112816b15262b041ef83248147044c00580a702d60894015805701462a4c134813b1afa36046a191870206071209dc0451af2138c8ff80c48227002c053816b044a158a06ac2b91ced034676e845f1ef6073406a40b19dba11640318f7a814f448401540638c7a243a015c00b00ae018c068802b0bfe38cc67e80a7087202c4242899b1bc502c671984ef211e147c67e8e3301ce08940b580ef12a5029e67e8e3301ce029c0168f7b117214cc8478cfd02d601dc6ea823d00421d5c3c581c3035208c408982368057015c005806301a207547198cb5040a07fc058844701de03944ac89a3044a0efc01540b19c6632d410280b11eea04ec07780e512b102c67198cb5040a085c923813d01de08fc07280b1027614c210bce33196a08141128dfb047a03bc05841ff9c6632d4102851f1c5e138c56c88e51f9e03944de41d58016018c06881d501de038c0ff9247027a08fc126896a83ff08940b580ef01c625620eac0570016018c068851f09de423c062c22502d62b62053c401117210e476e80a70bfe38cc67e80c51de9029e5c280a701de1282068d06700c501a67ac8f7501a201a20c9c4970325071629b917c81632b244ac8a93016201bc500406380c64be4031800b00ae34546988d7909d2147c1f88d7d0bfe2e2a068c1d50751018e005806301a104ee11289e902a503466be85ff03fd018e005805701a23b746be8d311ada17fc22780e3170a26d41df924f00c62ebc5d9858915a1034600580571a6200a41e483cf1ada113c6be85ff01c642d422c845f0c7a192c06a81af0ab5029e22784f0801707142f0800a80bb4a2c15982168017071402e80570016029c8bc855102a610e4053813b01a23bc40d5813d04c21ffc3b28fc701ca04ac3a140d18aa2054c21c80a7027606ac09e8c670fae418413080d0827706ac09e8ced027645e467c413b89c61afc09d849c814f154405380ed947600ae923802a818b319c22787db0fc603b2053c0a702a63b7428f80c51de213c427180e709e203bc12c40c582a610e422780c484c3138c41d40ed81ce13bc23c40c5881a0eec06880ef01da039c27180c51379096644282610ba5029e0a98edd087233b465a83bb081a113c0539247027a03bc09280ff01c6328c0998924814f32d4277851f19f203145d5400b838a017402b80a705060964162800b18d231ac4f34259858a0344072844109c6261c09e86bf02560ae412c84a485072fc46768bef0506279c67c4283930e04f40958805027704ec3fd40a7838a017402b80a7058a0a0c05381fb005a03b40738dd50eb641ac2778a7705dd0bfe0928b3885df492409e4283814e147c06880ef01da138c14182c59c0239aa141c0e7110a08f44b4826180de049c49340a7998a029c65a84ef19da113c2068777090a328a053ccb509de08f428f8cb501de029c071888512d201bc49341d1847208fc1b29132829b0fbc590814d21cd0716284805d00ae26bc646413b8f62113c20684e3254a1312096c1fb203503c60e288cc81db32d470084f081a33bc47008cf880bb017403383e100b903360928a66818b2ea4435840680bb0fdc89080ed07fa01742e080cd00520ff499280c4819b04b407683fd00ba03449928039019a074409d82870a3e03c4182830d06d9) (ReplayFast.packedGroup 6 0x17402b800b0206061409b81ad03a2011483381c509d603bc0f083a70bfa10642e687e70fda1fa43b7874f1f8e1f6426480e71baa213c4e583dd136a078c7bd89ad0a6616320f1c439077e11f42c489c683c3121409b41d1838a000424283f4838b00b401a81c500ba38420e2c4eb0816419c65784130fd23f1c072933b143d06b6705906719a612146dd81c902323d043be8f4683571c8c2fa41378206061400580570356162c28f81ad026e419c2aa934d19aa3adc07385fd0945067e8308461033d04de000840b1d4204dc668919f0fce1fbc83090bf08c20cdc57d8bad1b7104de1f08087026d06b62c5840b006a383402283688357040c0c2800b00ae382c75584e90a3e419c7058cd301ce03bc0938441110a268449389ab077e01bc2e9419f975a2bea0c2cad7020504de0008ea11d4a13942fe88fe826b20f466c4103826e015c205800b030a13ac02281350205061609b800b02ff00046a841378016354a09ac5fd107a3562098c67d07d103b696d85f4814f13bc53b40a38bfe053204dc343215901863a2837f0e75002e02b800b0146029c09b806101da29a400084eb016239cc04d8a69006a00a454f40f18f1a39a2058c00114d200d467292471e0e019e0f480b880c304dc05380a300ae002c0bf813500ce0004739806101370f847834061806a067c30581fd0a3e164c56c80610261019e0bf80570016028c0538137026a019c0008b1f1dfe139404d8f7522623c1c30580b101e104d667280011dfe3c1c30591fd0fce418452d8134826f029c0519353001606140768001026e06ac63989e68357000467a8e7303f60744112860b0ac504de0769247203e080c0e8860b01da000467a820509a204dc8998239080212620c2c0a70146015c005817f030a06ac01a80011dfe2aac67a41ab8356102c0008eff19ea39cc272841303f600b43f382450d4906ae2a88f7b087206ac01a80011dfe049c54241ab835602e400089cf1dfd06160bf80a70146015c00581d10c1607140e8860b035a00d4044818483a3000478341c5835a2bac01a41ad80023bfc67a8f0723fa081480b417f814e028c00580ed800235d2053c0a702fe17840bf81c50146002c02b90b309d603b430588211a2235a40d640ed83a2344465e8e690fde42fc07641d5a23e0faa076ccbd01de29dc07180b9248e0894076895883a3106c3f487ef1f8e42fc0e880ed20b646dc72341d1a48e02e482d8a771c8d07160bf85e102fe028c02b800b081607140e8860b10423c8c688917101ce1fa43f78fc7217e375414380ed03c6045c094922901710746275851f01de26f407280e319790716082817f82fe0fdc2f2817e835b12146f9417f8a12002c05180571b2213ac8f987e91f8e05fa0cfc4e509e638f20c2c22501da22aa0bfcc9520b63642076ce6323963442051c0ed20ce028a078c16511ea23fc0c2819b032a147444d88d911161304179890d0e4e18d4078890a829b08fc46741358a3e346c04388fe81db028c016800b0c0a015c09a814d02fe42cc01a84f3083200043f790bf01da492453b8cde81db00d430284190fde42fc00084f3005a03b42a8819e81db00d430284190fde42fc00084f3005a03b40cfd1b703f629dc9248e5c82ff00b430290b3006a106400087e70fda3f0c3c58fe102fe33cc9248cdf047e233c8478cc282ff1814016817f1cc646da0bfc60508321fb47f08001248e0934922849f07b235a46e3414d826a028c005860500ae05340cf81ad006a00040bf8cef0377459c736417f806a181420c87e720c20004279884902fe07140dd8cc319be147c11e82511619071621c812707a106ee00085770c0a22e42d785b30b36147c5de8ad917722e8c32a82f703ee20642b2417f9ef610e428f817e835b2b5c051417f90de21b40bf8bb6833f15447bd84390c0a00042758aeb0a3e21bc4368bb702fe33bc01a8605099505fe19685cf1e75053602b800b014604d484782250c0a00040bf803509e610643f39061029a33cc6778cc3109208f40fe84f519bd053601a84f30c0a10643f48fc70fca1ec43f68fe10002398c8f2814d1cba3b3c765840b11ae087a0a6cbad029905fe005800100ae028c09a908f044a18144c3817f09ca47f43f390611f861e2c07f8e5d0416337c767823d043e008429b927682ff00046778efd011208720a6c0012072127a09ac00b00ae13ac022840b044646b2081c223082103fe97189131075028e0058057014603fc0818039006a181420c87e50f6213cc17e41038206009c05141038146040407fd121014503460fe853711e1029e1d280268147002c30280570146029400080a7006a1f0464540a78c0a029405385d51905029e20584eb235a1fa47e380a50c0a029c30280a50f81029e47383ef20b634da051c00b0c0a015c0518001014e325c6a68d77047a00840fd91cd107a1f9c3f48d930f163f1c062c53724ee3d9a053c00b0146000402b8c971aee05346c982050a89028e00580570146029c0628001107a322a062c0010c0a03146a091cd03f643da062c83d014d02f659092eb103d029e302822500562b0420080450c0a13ac8ff8ad88147028c2a88577005e06dc005860500ae00040a68c8b09d647343f387e90ec63f1c3ec80a71ade146493383cf11fe10e484880e50f3a26f43a1847d000e3fac05e8b6b065e)) (q (ReplayFast.packedGroup 6 0x3644102860b042100ee0018275081e00ea108d0f709a5002e13a840f0bf21834005420789ee081a0ffc9a51b35047e08f8c80826b05241be4007808a07fc40f40038006087c13e821f0006103c0248cdb000e335410890b3195e04d42fe85052016000c10f800719aa0844859876f090a11fc2648cd6843f000c1088245211e087c0169015006a0004727840f0a0a091c7528401044a080445c84a71575091e0008c5326a6279a10fd08f107a00b480a840f0092087c1628e591c263b0c99d85051f8e1fa420d89930bf211fc02b421f805a4924207804908fe0ab40169015043e039441e850508361fa43f78fc7217e375449c8afb008a02140a480cc848b08448478003081e01240038eb90422394c56b8e0d00023a8441e82731d6d087e07780e515f637d40fc82b912fe0fbc1128e110402251a108c003042205fc207883d007701140408085014a00ec0e293048423000c0038d5483ab103c76840038006001c0ea8211043e0914000840f22c614cc0248cf319ea17f4207804919ea3b6c01a8243005a0e2466f812503f2330c12082b9068a33dc3108892848b103c024861d00023b6c077803519ea1414071824504ae15443d588990ba5091676d803501c600b41c48cdf03f2330c12082b9048e258210fc00303aa0ac210ec00119e908460008cee83ab487c0018007191e401c20780490516090c821903f103e4a2c0228c83081e141420d87e50f62075423f8485002606d41cc8c911902111c20592cf24ea0f3c37286210b523a3414f8c970a4a0c72103c4eb1a05000e7a8800283f30b1c223866c80d3039c3a1405584822912019cb9b00d2268a001c0070006103c024803326a607e401a80011aea303c004850501ce350402a821d1ae5015601085050002187423f8d710816241c02a87e500621ad20fcd003001e02543fe8361081e10041e58f9d012a44ec40a85f30bee188406341d5a60e08dc4d2910081930ae44b04033a086103c024847f0066121410f403388fe20f41219043103e052406485fd0066141420d87e90fde3f1c85f848501ce4d4414840339a5214dc01940c9890a0842019c5fd008a34d469480cb04021fb43d1874f03a9000e0008d6f107a103c0248d871b0a17f49a982451a6600046b7881f0292305460c850501ce106c3f487ef0fd63f1c85f8dd502ea05ec0fc820705de360c28f840b000600cc7be8b2712e618847b98d890d0a2ca2019c03308a20322177c81f02ba126a176cc670557113c294429182ea046468b42738a0a039c10ec5fd244e4cea098c67f0261084669b8d251ad2362a104c4eb0a0a390a0e7c2b90fe5067e2758fe4800f0874003820904fa04d4207804919b617f427b819f054632720cfc48b04fa067c64e8cd7081e012466d82ad039d067e66b840f0092336c1569037195e102c0cf82908413001c10e8c86839f47f43f3876f0992022410841099f6a0622003c21d021205fc00080070b2236e2003d0370469000e001800700a9042610e883d081e0124176820905560424072881f0292057413981cf05de17f420d87e70fd21fbc3b78fc7217e4cec17b9229022e05d41a642f78b2236aa139c27315f50bbe5558e10839f2aac709410985da082441e840f00920114249851f01de0394431886502120fac0e785f9038a17b426986f512e6270c3f483791f8e37540f286e904e23cec3cd86a310ba46420e7c40f00ae26f415686071d85042641e82ed041203bc20784930a3e03944d082ab005a0124022843707ba006c4dd881f01b2116c31e842f1ef6018c0e581cf039a254c4c1913312d204241d381630b060b3c34b89be82134d9c0848afb0646263a176c1050557103c12d82aa858b039c70942098926103c10442ab89260aac1b342bd816a01ca156c40f0bf2180402b420989fe082210ec21d055a3d44158c00119150ab67a8821d081e012415684f719020a2c15142ad881e01248218045010a05746488c830516049c28842a3a03a135a148c7e724610a2e8038c950bfa324a141cc951922320435f81230f690986207804884bf04ac0938cb084b3135c654421f9a4e34e46b48d8c843b0c4c10f825f1556011431b883d1a6e17f412c8d3509a61fb43a7821d0bfa080429b859523561a1469d4259907a011431b8d370bfa207c0a48c650fda1f943f4874f0f623f1c12c844b07d6157415182010439097e1898235955600d210fc40f00920c4c12f883d008a18dc69c8d91043e207c0a4820104c236340ae8d27023a08d2130c4bd120d097e207804900023d446ba425988161394263424586c20b0a0c2c6bf025609040c24223840241da10fc2431a9508761218d28842f4a748ab8904842320c40a48fff0ee64c8a105c441133907fe30e856d052217c20fbc3b50dbe204a0c9c0390422064c03241e983fa14dc94f41e38aba01320f0c0011add074629b82ec800b08fc15c81fd0a6e00120e2c0490c6506b67da83bf133d066633380f70db106165b2921c826f180c0fe86850a6e1652081ca5303322efa02bc0570016040c7588137030a384c0d68ceb1b8506b6081800b00ae04dc2428eb1030a384c2058eb920ce336c0008ea701ce467c3f487ef1f8e42fc19b8dc30aaa3b0c99d8e5926ce2bec0948366830b3ac400081051d4d04de0058d5b0207040c01681850016015c09b81ad03a2) (q (ReplayFast.packedGroup 6 0x3fd42b883f707e2103c024856a817b110429a40558122000a01dc003224200d46a88d5f26e235d2005c4df090e0312001c03b00aa000464580cb19de000c23f80bc8007002c0018055019a0eb48d687ed1fc21f9c3c58fc30002032c677802d17da2fac302924913ce423c66f8cf3029a330a066c0550002032c23f8cee819713dc06580550002261c6598251175a423c1198ca119860c3c01180a910a21dc468940cb8002015400580030c0a172c2078cdf003a091a05ec4eb19e100ee02a80cb0aee033407880bd0076323a05ec0cb019a03c402a8c910816002c001860504ea103c27291fd0fce1f947e187b1207e029405e80550016000c30282750b96103c903825b0506322205ec577008a09d41128c85047a14dc0fe85d90d6647fc05e90df15aa0efc24a40f1a51601149ab80f12166042461a80fe821301542758505197103fe005802d01e242cc0228055000618148f987ed0fde1d3c85f80ff0a6e07f42c7855d0876207a07fc045195a02149248485029233048278c9a81e3011402a800b0006181410391f30fce1fb48308fc30e9e423c04287a307d615743df805501fe331a066c0cb000609d42078ed108fe000c02280f1019a47cc3f38fc30fda1d3c084906100aa03fc8478cc681ff002c001860501fe423c02a8cc109ae4af2084c5770016000c3028275081e14dc0fe81e30b1d033602a84f70a0a32da065c04500aa002c001860501960fbc649802d0236342c8e687ef217e042468290b3197602149248149019a339a084c00b00aa000c30291cd0fce4184275840b048e042208dc0550016000c30280f1197641543f39061023611fc682411b80aa122c12c410999ce2eb412c40cb80aa002c2e5883d1926423c0ce40c58912042202ac003018a046c1028055000204b46b7901b1f8e1fa4065903a825b0314101811b80aa046c0008d72818b031402a811b0075041640f87a323aa31b2062c055020a067c00180c5040a4442082c00304ea01540ea40c580aa046c01d811b00aa361406280030016181413a840f09a613dc3f39061240e096c6b392df1a49031608d80031cc60842026c04d0a5e08c202ad08f00aa046c0018001001618142078e6315ae46dc2784055a11e0314859800b000604b40c28105040a4a2c0228605010a11fc08887a3046e0fac1cc855d00aa111c3f6820d1ef5015600580030c0a032c20a84031bfe22a402a916f03a104b60169249018b2b5c8478185020a000c08d800b0c0a09d420781bb038604b411e80c50196105471c8403009a29142ae88290fc2088a0e1c0030016181427b84d30fce03148308fc301fe37da0ddc11b000609d411282050016080c096823d04a203bc875418583760412062c7e91f8e1f9c3c58205047a00840624105a11e01149ab802d2516046c001800b0c0a09d42e58105044a398c0ce8077047a00840c28081010a49243d1811104e6475411b8233064a31b40d4806f1f46111c3658f7b097214cc27081c3043e106a0c2c00b0006046c03b8e63020a1814130827304ae38ec27b818484e7046c00580030c0a46dc70e42618016000c08d8077047a172c0ce8e6304ea089408280450c0a0c6c040808504a208cc3d180ef22662a4c543834906a60fac4a18fa30bda2a2c54a82f30dea2a5c1b5918910ba1d4407083968407000c102820284af002c0018605236d084600182038016181410841bba09a000a096c077209a37f208dc00b0006080c00081bb107a35c4205840f0b9609d412282e7235a1fa47e3811b181a303c004812d1a81046e00081bb107a35bc0058203000600040dd883d081e172c13a811b048b019c6bb4235848a2bd20ddd08f107a2b5c9a981bb1f2e279a0ddc0030002002c302840f037613c202ec02d00b9080e10180450ada4ae429c8084837708d40dd420388fe080a123c00b000618148d687e720c23f0c07f4203848e000c000840f09e2080c0058605046a46dc0fd92e6848f4164101c001040635ba10ec239047a1d9c6a042038002046c8708d768237000c00586050596134a033c61900ad002e033800b04c20872005c06700060004130811b048e002c78390b309a1002e123811b0016491c80f82028017000c03382610016091a08dc0030002019c1308eff048e2774005c0011ce607ec56b8035236e17e4306811b0015091e000826100ce35d208dc22b1e1503c6044917280cf046c001825704c2091c8598cbd0a0a03c499b924700ce3442078c11b04c2095c12390b3197a00b40019353199a171c688860b239603c2123c247211e095a123c0030236098412b8105197a341c27b8ccd0aaa344412391cb23e61fb47f0923b01722eb41518caa84af046c1308c94848b453c57e421f8f221fba104c49b027e21c208dc21f211e098410f8003048a398c0828247023611fc10484088237000c1308245048e087c13a8105044a398c08d825101ca03bc4a191b70cd1091e123800a8237398c20780b904ae046c00582090a3e403c4538a8f00de4cfc4fd831f1549046e022935304ea103c24482470236122c04283190465095e5418669209a01da08dc489017201149458239267e0c940e2848b0102021498b811b00de427c8a984d9099e121c4fc89fb0ca21a2c2348a02848f17e4306860b04563cb2122d3530b8e155410fc83d007609846c38003107a) (ReplayFast.packedGroup 6 0xb9a0bcc20d23560a2204dc09b009209b204dc09b02133d44151409b82f212d408483ad03ee032c1518089175a03c409e825f09d21afc9478849071a08fc0a4809b100505e625a81090b960eb40fb817f015212c406582a3011203c40a58179085a015c21c8f7b117216ac847806314321242258c08b05450f6e206844f09c61f543d88ee3098a052437280850bee00c41ed43ad82120124136844105463d4406584b101fe27dc04480f101c6049c1d644b18546042425884b593ee0a8a258c08901e213ec0718127096205240ae8175097e05fa258c0cb009209b41de813d0456094440f8619009901a625291510ff63d043ff87651f8e05940348ae7061912960938119033d12864e986f713a1127e227932b100112668418ae4892f09045a2444b8b9609d40b284930dbe0ed42e487bd0895125622080e5003e13ec10b447d82d608944a9447992461374514447788ae11847a281b520d11186118823704d20c5c18a8df088af0f241e380131432018c118823725e2124222ac53700a911468dd908c8897415c04f43a98752015a015c02b13fd111e1c686bf03d110ee09e872d047e02f221bc4d50be90eb628083ac88670ed436f8a30885f28f490b400384ae096409e838d0446000c12d441b827a1b7c1da840f10250ea620883a88833091c11e80a286eb0dd4470429d86ce152c14e441587060de214ec5f5053a20b2209cab91eda3dea0c8c44103223b02208c5f90c06015a033c6f500cd103e35c86bf0439102e45388ad08de11a423a88a3114a492c43944098c7a191a203c28b046a0c94199440395b23ddc5de43ff927a09a21fbd2610c1216521fac61f222d0fce0728cbe87e310c419a43eb809246c43668515238a4c0a19ad1bd066a11221f4c46710e50f86092891e877b04a427d80e308820ef2152c61b054a46ec7dc43df847e32220bcc11d0f8a1f440bc41e98bfe07a21e9c50707a50f66245813e87a7180c1c543d18a3e22141e6c4ef09f608421dec38d25a10eb61c986b7105d011e1f98046804f17ec01343ab9ece4dbc3ab43a98bf605321d3ce8702790e961d2841f08462e021d2cba308422dfa1ccd06b14cd00d61f691d1006a0f2a163d11d058e19bc7bd439781de0e2e1c589a3137a107c445438b8bf24c0420e842111090e265d6813c86ff420c731433388823b048ab84a483270d640c941e9847a07a2147c02f051d00ee992803a84270ccc10940058bfe00121bed0b30aa90a9e9a982a686f31de402443778c5e01221b6cbc900910da6710804886cf18540244365805e14f20c7c433031d0d3635486d8869308f441542ab98ce110407284e305550d164548e011d9d032603780c885ff038c17f40c981c603221a1cd77229a363a1a0c3950d11009e0108026855307ec05640d5990e0aa46a840018002035219dc0010a5505ae000816a83b300040ec433780021532196c00112550c96000850286470004412431f800219c2186c00125050bf60008bee85ef00045f8413d800204f2177c00118210b9e0008d7e8597000463b42c5800231a2158c001187d0ab60008c40854700046464291800234c2145c0011a3d0a260008d808507000463c427d8002183a139c0011e3509b60008cfe84c3000473e425b80023c7212cc0011c69095e0008eb0848f000475542458002315211ac0011af1088e0008f10843f0004787421d80023c4a108c0011e1908360008d7a840f000478c4203800238c20fbc00119f5078e0008eac83c3000470541d5800238da0e8c0011c5d070e0008de4837700046f0419f8002377a0c2c0011bcd05fe0008ca282bf00046dd414d80023aba09bc0011c6504d60008e6a826300046b6412d80023a7a08dc00118d5043e0008ef88213000467c40ff80023402078c0011969032e0008cd2818b000473c40bd80023942058c001198902b60008dfa8147000473b40558002350a029c0011aa501460008d7c807f000460940358c761522013c685040214dc029847b0b290076087823480071aec0fb40018002009c00e840f000601548908049007200fc1f883f707ca419c27b8d910896356c69c8e690fd21f6405e4027803a103c00193530092000401390670076361a013c027006a007402a840f0092000c7538d751dfe14140584027803a103c0248003004e00fe8338d74806b0074207800322424d4c0248035007638f200ec40f000644840249067003a0404051401d8006007401f83f107ca115c22a80510147000c062801c80a3208c70d80ac807700fc1f8813107ee00a429e91e6803b00748338002803b032c00086050146078400e803b240e350201dc40f0006015489080a303c2032c01a8001043a181402480f107fa00ec6b882450816014420c403b800603c489080a303c200d4000850526a600e494d83fd181e4aac70d814902be34747a5811d1fee03740ba93270efd007620780550002012400e803a81e3000c89080a303c2032c01a8001043a18142828d731faa14dc0fe87e70fda403c7e18fe10e9e0e2c52282890b1e17140f5826d0acd028e20780032242000402480a31a82033623f81008147032c3028003224200d42828001181e4d4c653841b0fda1d3c7f087e70f163f0c6b98493043a14dc0fe80a3026e17642ca900f0d060e2c23f92ab0d3a04d46b840cb8006419c02a817e818b))))) (q (q (q (ReplayFast.packedGroup 6 0x31c8554123840208146fa409b8d7e048c0c8404180822db417c899880830bcc17a89be801741648008041008a055c7cb9353013606fc289800a837f122c80080170462026c125885f012e01240078e19019e03b40e285970b420f2a04dd12508fe217c04b809b0092400400b823102ae01040228e1904d20064192848708ba06fc173828b046a0a2435b84f9066507c602481c98d6e0b9a0dfc51322d106ee32e86d880171bb400541b78096039c1f941b1813e01cc7a88d8e813f06dc74581b11a1e06ec7948201040e09d41128d8f011a027c0df8e44813f363c0dd8f29036e3a2c05b898721663cac04f80051e4106ee0db8e8b0362343c10381bb1c8a189c03981fb1b1e0fe40468f7f24de16b40dfc0ef26b906ee10380971eb906de8478d8e836341c410340ff81fe008c89081d4814f029c38a870915e5064e9038c8482ff02640ff41258c3e481c07640f38046052c0468119024e049465280f3193d052e08c8c808287288c645411f8296072208ec11f191103ae1b391bb01d604741f68b2106da10d40a184910d5a17d20a1c3ed164210d424184a905b244b208ec0eb06ce46ec0a180f1023a120c240817f21de0fac62f811717be2fac5118bf482ff29cc1b385f30a5e105411b411d81d6050c07880b71902323c6458c91023a288a0b1c0f71be103ae0a180f1016e03ac018804506f21b946458c9109de0332075c37706ce059c22885570a96058c16b8eb305b22fe41128b2101d5059e242836702ce0fc41e7416780264674042416386ce11441e18fec82ab1b940664143812e130c81f8ddb06ce02cc70a864501f2003c1b3829d091a0cd41e740b386ce025c3fe8f5d110e02ca09cc5f50916136c12a412d811a48b2078c0f10102005c1188215190503c6078808d1905046e0408083002e0104083c9a5233a058a01ac3650069040609c8699034e3dcc927918681a70aa40f040cd881a127a065c1e10196078c8a6812c819316b411240bb8942275205bc2af009102ce2ba85f28163059407740a7956e1bec55a407d8ed2142c2d6895280eb2e1420f8baa80cb116422f863d05a61a5a012c6b70a02180c15b8a3f06ba2efa000c065071a008c02580ef01ce0c6c092891f076a238c48b82bf123600041d7837b123a2464193827f12621cd4496400180ca008c02580ef024a039c18d838d123e238c48b81fb057e246c0008e63126a0ed400f868f125e01d403e847880030094000407d8046111402e845d026a24948a68469018a14344934075888202cc237846501460fbc49389250a1a117a032c023009603bc18d80bd024a0b1c59f403b8046012c077831b24120a6401d838d05fe02f201dc02301ce0f82014c31b037e172c04380ef011610ec15c8029024a04ac07881e103a207ec072847f128e080c1128e0100ba13c2014c08701de022c18d82b9005203c40f081fb01ca251c48d8f3312c100a615c802301ce4d0c59f40238012419c0b28049004600ec23f8485096a1302011c0e3004610e411a812709f649ec3bf8ce12555002600482a2803708940b581c512b1002604d8009254604f2004c02905fa0bdc00d80b10136407c017932f06ca443c1df81b1001100a600d802900ca1eb40248165019901ae945811a80cb419c02a402980720204043801b0052019402481650201019618d801b005200e401180f7253606bc2458ba48053028c04880bd004b01241de82608037006c04d8165004a147c0248091036e0c6c83381bb020e09a40a383cd1419009601c929b02ca0124014809100460c6c01283af204a0bec181848b00d6019419683bf010e12245d881431566462c0aa40258092008c18d925b02ca01240488023036e0c6c0df8025028e041c1348212804b3a4c11d401b82ca02dc0118091014e1d640128087096e01d40c9847f063606dc01181bf02ca07c401c807d01a608b400d40a78122014c23f80230872049415c80e301761d943c080a7041902de0718167016e0ae40b2804904da09040db831b01de07e409280c9123502de0b3802d1d9205fc05b87611e8211fc186416782ca042418d816683ff1ff481f8081054e07fc04140b781c602da0ffc01703fd08ee0a08758837704a411a41078476014a034c1bb092601a2068c38d03f60a343c4879e80bf172c2084023a24200e4014805f0046034404387591ef63dd4819922d039a006c083814081a3008c87180912242040490392ab1c363ff42448318809f0a44274820c8047419c02782e100aa008c12f828a80470124173809100a60154890829100a2111c09e92ab0292057418a820d046e049c0d4802301a20e643c7425fa242097c148404f8052013a170c05f046907760ee8967161611cc58341dd83ba25942368b0883bb119c232896c80bf00a43e48f9f07920ff41c2805f01220714170910c80bf3e7c01483c907fa1f241c282e11f3a0b9416e82d3264a00e4040805f03ba31342fb85f30e5e1cac34443859f3e00a41e483fd0f9212fc16d8f9d25560e142fb44c1852204c41068a23051512fe89092ab08fe12140b144bd809212e41398603029912e630485fb04ad12d6148811905150a061408287128912c646988db08ca2352216c8eb11ee11cc44143ad875a23bc2368880875b119c232888c839337740e4425f89f6038c01182178882085a0fbcf510092) (ReplayFast.packedGroup 6 0x244024861d2376056402091090376037c8c980f481bf022c0fc80490c3a01040dd80910a4602ac13a93532376056488480e90012039c06f82b1055a07440ea82590d6e2cac5b78f7d03ca07ac56e85a5177503d64de89731332260c07a89c0837706ec35385f481eb0dac1988713048103a600482e901d203d44cc82eb130501060fc93530c3a46ec0ac8049011602ac2918577012200240f981d501ce083c0f382e901ea0102107c61d0122128a0f9c37301ae10248c086a708b62afc36c86670d11079e0fc8049011602ac2918091001209d410e81d50362096c13e80e710661e540f3831f0d7a10fc24e87fb0faa319c087921f0511079e0488275137e2db45948fcf06d61f2c56d408b84ea07e49a986f509163b14242851f009218848dd815902b63a1c814808b0aee07cc1cf8e4b0dde3cbc11382a105d21a3c0f3874508be2acc3708ad30ca6083c5b68b29177a0dac0f2826b04f9083e18f8bab08ca2e8a0f9c20f008607ca045c1f9090a3a1c0248ec526a618848dd8159091608ec04890290a3e022c98b839f0e8a2acc370863d01de0d2a11dce87048649640fc8ec5090a04f4245815b0c42147c2fa86ef07663b4c133808b9d0e4cfc121808b03f212140248ec5091608ea0f3d02f0ada1a3c2de81e70e89090613e883310721e543a88271059203ea0adc3cd03a2138c101408b83f24d4c242862123760564762848b0a3e02440458637243e31743fe824122be056c1138f2f1f9e0c2c4074241808601ec987415985a60b740ac814e8477024400482e7046a0a440988051009e015401b83ab074d089e6e9814e842f089c10b89570b0e2712113c9cb12b215f44e342178af216044aa42138d761adc05c42098af216144e641ff8aae152c1124071811a07fc0384123824609720ffc00b091604b40a041e9883a07a4229846311dd07a6232846911d9070604c808d1f12002c04c808d091629ac0a041a388c625420c9c08d1eea22e47bd83f9083a27a420982bd111621f414388728287256c23789528133002c0a1809902bb039408c4143a0e203ba04cc0990016122c10440eb9a56081469b40998016122c24d813f012603bc00480e501324264075892709f6141c6c440eb884603aa090d03d0c3603aa04cc093001203940778099027e126c04e8d331a563b04371875b15fe34dc1fc8920823341c40044109a2961172078c15d0105033627180cc81c717fc98040d98232047a063c3e307ca0f9c16c8571221d011e27d8216804b27142bf89c88013009408b800901b2323c0d18193024e048407881431901009600480d9191e009464881c101e213a40638c950212321c0d19207190a08f40c9804701c607a4022925d1926089401585ff0a6e0e0464b861f15b2107c22b41e98012036464780251922322c1ed929281c7002407880d9191e00946488047207e020c645915f01c603bc22784411351070600480d9191e00946488193012e40fc04080831916005c0a48151046e138c7718c81061e4b0440441a38326011c08480c700123dbc7fe8111010a207c007804307920f3c21091b90be50626077899e82972524083c383215904061188351046d03662428193008e0094084800917ba2f6c2408483031203640838517012e428470a903d1ede01fc3e7802b02022b4a083c0091902009464880f10296047a06cd1d1008a0fb440f801307ca428406c810683270024151414381f2054400a924081e70b5417182210b8101d63019290808f009400480f3018e0a8c0848bdb008e325c03a811da4d610c4817846100260a9203ac0090546011c64b861f004a32440798c8f09c6031c64a8109190e324c2ff811d19163b74227807511e9047600482a3004a01141f68b2121aa036404240478012031c64a80f3191e0a8c0848025192210e461881930ff614cc1ed8c8b008e0fb40bb847681e70024151802519222f6c5ee84a7095e121481e8c81192612b40798c97157213b43428a41023204740788097227600f441683a1063903ce00482a319020094648861f235e36641f680f101e6050a0c9c0090212321c0128c91018e325441583df0012042464380251922031c64a834903250096004802508fe323a012c00b01e2008c012850f09f6068c24980090425009600580f10346124c0048109190e07fc0638c9707261adc0128147086500960ff8009192e1adc0848c87001603c41c981e909f6008c0e080250842108c5ae835d171d00960e081ff0012325c35b8109190e180c00580f1072607a40d18023004a107c5b0835d173907060ff8009192e1adc0848c870c06002c078839303d213ec0d18023018e089c0128a53145a107c354853b1e6e1ccc33b81c0844f10842118a3483d3002c07881a30012042464381ff004607a41138c970c0608ec30d889484770024249822d80160f62113c1e9001603c4667802283d3002400580f109f6068c249802303d2325c28782138916084a0f4c0090212321c0ff8c93001603c437a83930d6e112c0f48192842704fc07780e3124d081e59087a3103d07fe06380091929042608481f9813209920dfc665079d031e06380488347002c09380f081d713342fa40c7818e03ac1b381388217042c856403380663b740e0400993ee0234044800901e1055e1188233002e0c3c11340c786ce17d40d1825323ba)) (q (ReplayFast.packedGroup 6 0x3c491e8429114213842fc87fd0b623e1c1ba930081e3001c04b800b207e01fc00783bf01d61ff42d88f8704520c0c34483ad0962107414288f481d7025c07840cd812e002c81f807f001e03341df80eb01e32294451846308ce11944538873115a146c7b940eb800e1ff44f485b11f0e0772066c007114227a44594035805e4a2c1f68b21056600d2063c3ed040d030600380ea8133119c56740658bae050a030cf890966002c81b816280b314dc11e8a90804b11c42358ac48027254c2348950802311fc04c400f800e422408f800f207a004404b8d990ffa40fc00982251f0e08a40a981a5060605440d384af0c8a3e6c06740138022025c7b78ff30022025c974811f0022025c007903d207e41bc160908900fe0da400480f7000e102c45a8e6307fd0046007811f2112002406391af07da0044009802500b203bc0728143129d01660048edd01de03944a8895b08d2254a012c0070022003c06391af07da187c07c82c1207a047c8448009044a23940e38fcf005e054c21c8059258e018488780e5004a03c2030c2d7024501668d7861f1f5e060c3a284ad0c75004e00381f50026004400780c7235e0fb430f82c1207a047c8448009005600bc0a98e95087201940c780c1019a2e5c030805901e3361469b8d8b1ae613ec07382ec819b1aa4147835b06ad0306003802b02a63c043a24065800e004c06382c1090a049202cc8350a5e077c0f790db1b41004e0038011001e031c8d783ed0c3e0b0481e811f211246c48e486cf136208942fa85f30dca1ca4297823702da04440868167006200ac0098059131a05a46978d33019a34d202cc0071aaa2bec0948d2a8027001c06083d71ab10046063861f002206ac8e44011818e187c0d590890012003c81e82c1018e46bc1f680e501de0c0430f80131ee200440ed82310a5e085c03b81e5128e25540de89428023001c063800f0c3e40f40098859060e1d0437582e9059a19847b891af0782422400482c107da0394077811f00ca0c0433c86f5176201640088a9d25e63da202cc31b01e225144ac894b06d603ec140805904dd004e00390890012003c81e82c1018e46bc1f680e501de047c032861f02a60f3c112801304620d5407880d7929e068c4a940c781f2003c81e811f018e2ae47e283c7059e10840ac40c782ee031c0bf80d702f203e4844800901de06dc0bd40c78d52003c08f804507da477c063836d0789035e08e80f9001e047c06b842102fd035e0a580d6823b001c0bb80f9023e14ec15a81e7023a05fa0f3c3ed23be43545904177800e003c08f817703ce0fb487391df164210942f690d50a7602820f3c17701f2003c08f817f084203a498a815883cb001c01541bb805e077a0c4c00705a20b6c1db418383da0a520bfc00f023e42241e38edd031105de00380f9001e40f4844800901de06dc0bc817b02ee2f1a0bdc11f03620b04007903d211200241f684211baa1d543ea817b004a15741d88d7682f7319c7844179800e01cc160800f207a42240048175840a364a08ec4210be9042e4a4808281f3003c81e8fcb01f203de55c80f681f34224004800f207e0394077811f00fe22344428469110503de80883ce801f0b0400780f7012e1dd207bc00f0956003c0a3813f062a042a007c179000e003c28a861f0a36422421880f9083e05dc19a91bd089218fc33080f7023a089455e8d90823b001c08f811c81ef001c0bb861f023e422408e800701de00241128abd247e039407b40f9801e146c08f811a804b00944e589d10af6271a012c209004903de494892d0ba224c2007c11f02ea10741e583c7001e129c07b852101f237c20bac17502f30f1c1e7841f202105d608f8175094e1482091c007024505d608f80972276056641685f482470b3411492b2823f11fc0e040f5a6260212078ce631279028618e80a10e1a1c0438d8b7c81430284384871517b102865bc86fb16f50256003812281230dc469740418df21282003c04102fe001a045c2010a6e1cc49908496800f3d44003861d05860a4413280910012001c30e8051011604c412180550c420a2402482e700820a2c14b8f550eae08c411990610a5e10bc3e2847f0469022e121805501220024003861d00a2080402482e70a6e18842fc90430522014419b80e70b2a11ec6ea40079ea2001c189809100120a440738131007e4d4c02082430bea022c02a8ee10042457400b8183041a05e494d80850eb6141c20b814920d605ec0ba838726120c8a045c0410be617d42978ee0800f012481f8095103e0a44173804101220024073808b0512141c00380a10a4a26f42fd80510ada25242f84007a07e0254148808b0512141c048800901ce012440f82e7000e014419b85fb086e2ef47b989bc81171bd40bc903f012a0104148828b096a047a020cec5090a07e402481f90116010424580aa80833d440fc808b051207e404580411d0e04f47a880f101ea0a4420786df072201442fd852716de0a7c5df40f583f207da078ce8701161b7c0fc813d01e203d412d9143044503c604581f901e202aa07ac1f9011603d4078852281eb07e40458e87027a103c4814041a6a60d84242804081d30dcc22680e90e2a1c345b940e9889a2dd438d8bd28083122c020861d0bea022c1c182a7052608ca06fc29b0ac101060fc808b0156148c2bb827526a6) (ReplayFast.packedGroup 6 0x8483880cf01e60194090802f01fa00ac0048071040a03b4073800f0aae151c08884e1083e0f24071910f1b0d044600780f300ca16c48388021022200ac00480e700e22bfc3ae874f040a00bc29981250b1e16541c5855d08de3a640d683c9084226b2092c00f01e601940e585b1005e17e421283ed077e122c1a0406580e241c4004802b01ce08140078559004221cc4a1894d0842107c1df8959129e0a1403289a7129503ce0159071001201c410280e7001e00bc01080f3039a21cc4a6841f07da0efc012848b072903b601590710012039c0108165001e02347ba80f324c5033e917802b20e20024073807115fe1d743a78205001e155c0108533019e0fdc0928d94819f00ac838800901ce01c457f875d0e9e081400785330bfe163c2ae80ce80e303b4007855700560084038922f1b220ef46c2407181da41c4004802102ce0234038922d207e0d120b3c00f0a8e00bc0108c211ace059c6b983ed16424744202816e82cf03b40108d8520e200240e082ab1b1503b69178021001e151c2ac8c21184631b2003c00701d90006003800080bf001c02f401b800e006a069c00701a5049600381248077001c01d40cb800e032a0b1c0070971057e003843282b3001c23e4155800e10ea0a9c0070751019e0038066829b001c20c4143800e3ea2001c007000504a6003841a81ab001c06a404d800e013202bc00700ad048e00384bc8243001c0e340fd800e03f208ec00702d5046e00381d88223001c472410d800e14ea085c007061103ee003902481ef001c82040f3800e27a2078c0071ff9029600380a481d7001c12b40dd800e071206bc007048d033600382448193001c0f140c1800e078205ec00702bd02ce00383b48133001c1db4095800e0532048c00704d101fe003822880fb001c1104075800e0892039c0070179014e0038052804301cc0108493001e153c57b407387f200ac838800901ce00840b280ef0415016e015907100670024073816501de2532010c03324e6003c2a5926b07f200ac0b29071001200846a58d4501ce18c407783d31a9900860199071001207ec02d9273004207046c18e01107a35ba010c02b006641c400481fb047a003c299927301ce018403a802107f218c430d92050ed20d0a030c0210f3e1e843c5927880b749cc007854b07f200ac0b290710012361c31880e701de3654283807d1b1a380441e8d748067001c9399071006601cc6678007107a0352019c0330dea00ac0b2903d02421482019c00707f24d4c007854f0a7e49ac838861b01e631b2015c033012e00ac02d83f9247a018445c405b8066025c0158f75047241c4066800700b600cc04b903f00563e2408b8f8b206e261c0059071001201fc57d84990d7e06440038db9055636fa03fc033012e00ac838837f0011016e003800f00b60efc0198097001640fc03f907100563dd44f48f8b016e00240488025012a08147918f2705563c1a04ac0071d723afc1558ea68123001c007805b077e00cc04b802b1f16261c7c480b7001641c4004851b032a066c08586df01ca064a02dc033012e00ac7c590370016058c45c402b8066025c005800f005648f428d810b1eba1ff481f843c8057001c019800f00b600ac6ad8543016500ae00783f900b600cc00583ed005602446c8402b801e00cc00583ed00560246261829c8057003c838800907f2016c01583ed0066025c00585331aea363463387dd0e9e0fdc8378d948057001c004802b0aae4adc6ad405b800e003c83883f90012016c01585590b9600cc04b800b01323db408580950122030428b841d069a15a2060c3f9013200cc0078f6d07da025c005807f077e03dc6cc409998b600ca04ac00702ea01ca048c0070c0617ec6ac405b800e00cc04b800b07da01fc00783bf07f241c407580f10ffa3f347c3805b085900ce00390710012003c048808d1a5600cc1fc83ed077e107c2108d37018234bc04a8d390bfe02646338d35213234ec7b6868508062bb45d388e51f9e11c44e84099a0e2002400785330fba1f7c3a7875f0b2a375423984750749025600380090182300460181ff004a3b646264033800e41c40048091011a34ac600800f006649ac29f854f0c3648146948d2f006e41443aa87d518ce214c69a4033840e001c048808d20e2002404a8d351a6e34ac0078d2f006e319c3ef80330ebe17fc7b38d390aae34a204ac0070122023483880091a6e03046008c03001e3b643738d391eda34ec740868508462e3456184f901920d9469940338122023483880091a6e030400785330fba1f7c3a7875f0b2a3754340868501ba34ec30f86e7006502467ae80d701f60fb4838800901320304048800f012a0efc03f8a4d0049024604880d781f6003c04a83ed0ffa122c7ce80ce8123001c07d83ed00fe107400780950aae41c400480991a5634dc0608d39012217fc5268ad08133420c04ac9f701290096569865f0772035c0128099158d0426084807e812b02541b3809520e2002407d83ed1a5e00dc007842b09c234bc6008c031db217d40aa8d34812b001c07d9071001234dc6948225012a34e4086842b0bea133408d410da0e200241f68d2f006e003c1df841d0c3e34ec2d48685004e175c56540fba02203e61e48427094e2cdc00740f783d223cc475846f11ed03c60038097001640fc03f800f019a))) (q (q (ReplayFast.packedGroup 6 0xf402589d712ee1c5c38089d313b602bc4b782770035012e01e87110df61c344e8897513b2262c05780c312d9008637a8143060a0074072895d12a61c344ad401d807a1bd402e801d0316012a00ec001007a0174007801b0dea0074044818d0302054419283d701ba16d451c8a270e2a28d200ec001007a003c00d86f500d601bc29180ab00e200740a5824d0bea17dc010859f1cc501ae007803d00ba01ec37a806b010e104c26d80f50b3e17da035c0710119017637a805d00d6041a037c08f007901ae02e800f00161bd407b86f108264d4c10c85990d1a1f4a02fc0010dea0504109815e80bb003c37a80558bea17dc2cf80dc80970c1c0a1403f835e092c1174013802617e419f80de807b003c82e804b1f12000402a80490096006c37a803f05ce0bbc017860300ba04f436f8091071e294c0d7815f1462037401e855103750176024802f00aa012c8368351112d0156000805500960cec19281270522054418a821b232d015602580011f1208d2025c001042a012c0a289b7028d012e1a7906c807700040b8402f8002072411a402985aa0b7c04c40138026037c38a870917ad004e06f8b770df62dd2000c00f0026022c03f80e50002021c01480010116004c04380e500fe00bc00d8767007621cc0fd80548077022c0008013010e039403f801b005e21d43b3803b111601d42dc85ad0b6e168c87383c7088a12cc23f87c2807709ec43b402f8026006c045807f01ca0004043802f0076092c7b7403b8116027c249809106360d8c1ac834f06be223c43e887b10f2196435082eb06221ee43dd87a910aa0aec36086c303f6180c38788731116017c446402f8026022c000808701ca01fc014c871090a12d2000c08b0026039403f802d249204f484782c700ba00bc014804b0002034a014c013013e00bc7c4908f005a492409e808b007601d412c80ad005222e42d98f7a809704f404f8947122e0cbc19e894b12ba02cc13186f508fe015a017c05d009600ba02ec013013e00b4924908f004e022c072807f003601e4017805d00ea398c4a1404b808a01bc040402fa11e004c045807f08fe00bc0998117013e00b49248027058e04f400d808b01ca01ac1c6804b00c202ca035c0e5013a13c406980ad015200dc0e7404b92c625f40378093057202b2017c08b009612bc45c40138026407c017806b008a4a2c159810480d7003c009808b001602e4058800b00d502c600780b1011502e61658e01058902c6619804b06c9004e007800b0116006c00980b103f6398c0628e01240a04d2058c013001e002c859808b040e025202fc5b700e9004e058800f2166022c00d8055001607ec04a83ef00a214dc03a804501ca017c6ea875d0e9e020404291ff0b2a061c3d180128163027c859800f05cd022e04580730069022e01c808b011a029e01c80a580e20202035c06b1c020a0a04fc00f0091025610681130261001e90380068127006c1c6887c811f021c046c023052100ce005887100662242045c0090101012e0258400810f012c052407f809603ba03ec04b00fd01de025807c80eb012c03a400981260022039c08f001101c60438008807300e400440038236000a02cc1fd00b10106359804080cf138c1ea4065816e067202ec05d0aa9009e013801a80c30124033405f80be006a02dc2050035014e1188347046d011e345873e8037003c029800f00362b5c060401b801e008c00f80e10036035c0938441008e02f424580c9100a0ce43ff401b801e014c007847f0192008c00d84391336121405e401b8036003c23f8023003e012c0b280ca80373dec00780b701d611fc064849300460384025816500ba00ac04a80ef09de016c039811d00ea006c0ac894f12b21bd439c872f0952110c4a5895f090a25741b780bd01161a7202dc00f019a4d4c80f8840806b42140044033837203ea00cc151003100ae2fc815304e617e40b18056804f05545418260800704a40014021814e0bc2007c2c1001e047c063907101a90046030828c801f41c4004802b006e00cc0108065006a398c0ae8dd50eaa1f543ae874f00b60044007853318ce36346a385ff004e163c1fa809e805700cc838802100ca031c00480351cc600ac0ae8dd50eba1d3c7f08011001e14cc6a08d75047a17fc853858f07ea35da019d07100ca031c00480350056016c0198c1d180a45746064033801e00ac02d80c720e2008400480351cc60d9c2a1829d189a46ec2a9807100ea1144636824f004a107c019405b80ca00848388009006a398c03a802b02ca122c23f849b027e03bc3cb401180ca00848388009006a398c03a80111ae60fb402d401180ca00840159071001200d403b915d0022362a038d07100560594077802b20e20024010803500ea398c9ae4065804241c400480351cc601d40158165001e023405b903f00c601941df81091146229407783e880cb00b404680f8806b41c4004802b02ca039c03284fb072e00d401590710012039c0388aff0eb641ac0328a75040a003c2ab85ff017204b41cd8d26806b00ac838800901ce01c457f806509f61d543ea8205001e155c07680b1071617fc30481251b2a143c6c6803518ce35d2058c02b20e202c2032c02b20e2059407780cf00e241c4004802b01ce003c07980650b62038c81f887f111a16741df8889110215fc237838a81c7) (ReplayFast.packedGroup 6 0x394038400d800200240058291003600340098628802b0004004800b03a20a4400d800d002604f40958f89208e01c405680d3058e0ae44f9810b12350046245813f000a2244004914b001600cc43883a31cb50026024801d13ee001400c801d002a002400880510522013c02d801f01c2049c0be80810f0200c492a401d80020054004801b0032021c072807f0a3e423c03a8e6302b6254a00cc00900310056053803500e60232004c007002a001400380570022002430c81d50512096c0d880e1017e31d41c48184802b018407f4011800e000410e80610002012411a908f0002001410f8223014614dc00d81fd029a00ac00a81d1004603840084005800200140b2800f0036008c1c6813d003a021c5d68021004a084406c819e804b003c002802302ca0074043802100360e3409e8bad004a11040344025800a003c24a802280430004003800f000a008c0b2801d010e006c1c6813d175a008410e849503090086870800f000a006c1c6813d0046059400e808704a2038403f908f1cc601d44a2827912850076007800500360e3409e8a6b00020014007802302ca039c03f801d045a122c1928870803b00040028165001e008c03f80e707a10016007800500120066005801500a20064039805b012a000411a8045103e43f40a4813b05150066000800b046a083481f8083010204c40a480670071005604490370ffa41b482e903f227618d4128867280130004003800b00c203fc10e828903620aac1be810e800b001400d800f0092002410182910027001c12c81d514d6094403890e1000e04dc02d81d50dda423c02685f7015a01d4032881f07ba01641df84cf00490026000804904b212ec1488a6b04a201c45d68009026e423c11980ad00ea0c5c02c80630921002600384bb00c20752002c01b00020024007811b03a2004c25d804900c2096409b8005015a423c14840138026003c101800103a20024024848b04b2026c04e4013823200e40528290801b02dc1484009801e04f2003c00f0002001c37a800900921b7a004c00f00120034000803d0026022400386f50202005c2ee8019010a47fc86f8325049201541fd40138002001c37a8049081201bc5d68a6c801300f4038800900e601ba006c0010016001c01e86f5010e02dc016834d033206fa003c03d003a0034181801300e6062c003801500ed001e009803d001a062c039801d0606001c03e801580860212003c001002600f404b8089001a00a40cb81a1000e005419091b306490056009800d00520e7401e818b0016007418186f50cf62b34324814e800f1bd4009803d0112008400e80290b6e16942f78015000d00a637a8013007a0224010800d003a1c841bd80f0804300f400980970091004e37a800d00520624059801d060604349a98143009600fc03b400d801e0124007801d0dea003400985bb0b7200ec0744013803a003437a8fb700250036007801d0dea003406e812300263eac3498f7f0cc200bc17380511fa211545e74013801e048c37a80dd0042007401e879301d213840098071211e01d2006c01d0dea00347d585ad00a603a2009c001001e004c01e86f5005e023c081801506490036007801b0026007401e86f51efe00bc173808f0c060104006803b177d00360008235007a023c005820d00e6007c17386f50b46481409883bb006e006491c828b064a06a403680a9001a3142010c00f003a00f437a802101ba16e42d68f7f00a600bc047804116dd014e00786f50075008600786f500760084007801d0dea03a47d58f7f00a600bc5ba405380421bd400e80e91f563dfc007801b0c060b9a010c00f0dea008401dc0010a4e002c28e4021803a1bd47db80e88027003c0008013003604f41c780210676051451886bb0d72012411140218002006c09e838f007a1bd404480b7065a05040af805f0d72088a009c021091600ec00940218002122c009803d0dea025c290401389160004010801d0dea004c1c1805300de04f40558267005a075c87440538026007401e86f50012014c074882d05b60b3c30d807c80a7014c2dd85b70849014e185869300fa18e416d86f28027007437a80a124ca004a010c01d007a1bd4005809700420e0c05080130b6e0372010c0210083000401e8089012e002c10684e704690086000803d0036025c09e838f01120cec00e8a2b16de099c19592ad01b60ca200ec001007a1bd400e8021001601cc04b80890a3a3f7402080a10706014c0a890ac802b0544005812f0029014e000823503e2101a00ac48f00290106000803d0042065c0c58097011208d40298001007a008404b804900161bd47ee851d01120cec1098a42802b0e0c3798115002a0582010c021008200f2010c05d00420074072807f12ba256c387894a80bb000400e802100ba1bd403584cd0a4101ae010800f000200f400d808700fe07ec84780d301460e4c0e9405d800200f437a80a10c5602d2010c0210dea02cc029c085002e014a025c0390109008601e802100830464038806e8043000437a803d004218ac010804b0dea050c182801d00ba03944af804112b90176010801d01ca012c37a8143060a02ec02e827f003501764ba89770dee25e2025c6f509aa2522010c6f502860c1417d801d0042016c072803d009627044b98983137e030c37b870b12d2270c05789bc8097)) (q (ReplayFast.packedGroup 2 0x432200ac007000a04f405b800d0046002400d825b0916423c11581c304c2009c2fc80d0800b00040028007001a2eb4252800904a244cc244801326a608c41198f97002e06cc0da86b106a6121c04291530ca2052426784db02e61dfc3b78157008e0612009c00d01ca008a006c00900160a440068f89002a) (q (ReplayFast.packedGroup 1 0x4004800b001a008c0098003046a0a2404781270021000e000801b000a04f400a823f0012002c05b800d0046122c847832d0272000c2fc86191cc6) (ReplayFast.packedGroup 0 0xf000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31342 : (runProg 6 (evenMask 217) (s31342,get4 s31342 0) p31342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h36 h38 h44 h71 h74 h85 h98 h102 h108 h119
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u87 := (R u119 (R u85 (R u71 Z1190 71) 85) 119)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u71 Z2000 71) 101) 119)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have good : Claims4 f s31342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z5084,Z1005,Z1005⟩,⟨(R Z1869 u108 108),(R Z6042 u6 6),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2873,Z7407,Z2873,Z2873⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),(R Z4742 u8 8),(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103)⟩,⟨Z1210,Z5304,Z1210,Z1210⟩,⟨(R u109 (R u101 Z2307 101) 109),(R Z6715 u6 6),(R u109 (R u101 Z2307 101) 109),(R u109 (R u101 Z2307 101) 109)⟩,⟨Z3052,Z7553,Z3052,Z3052⟩⟩,⟨⟨(R Z642 u45 45),(R Z4886 u8 8),(R Z642 u45 45),(R Z642 u45 45)⟩,⟨(R u91 Z1424 91),Z5462,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2451,Z6862,Z2451,Z2451⟩,⟨Z3270,Z7786,Z3270,Z3270⟩⟩,⟨⟨Z805,Z4983,Z805,Z805⟩,⟨(R u91 Z1591 91),(R Z5757 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2654,(R Z7015 u6 6),Z2654,Z2654⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1036,Z5123,Z1036,Z1036⟩,⟨Z2056,(R Z6086 u6 6),Z2056,Z2056⟩,⟨(R u119 Z2894 119),Z7443,(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨Z394,(R (R Z4789 u8 8) u36 36),Z394,Z394⟩,⟨(R Z1249 u87 87),Z5348,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R (R Z2353 u38 38) u45 45),Z6770,(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,⟨(R u57 Z3112 57),Z7654,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4911 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1504,(R (R Z5544 u36 36) u87 87),Z1504,Z1504⟩,⟨(R Z2484 u108 108),(R Z6926 u6 6),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3288,Z7836,Z3288,Z3288⟩⟩,⟨⟨Z823,(R Z5014 u36 36),Z823,Z823⟩,⟨Z1644,Z5793,Z1644,Z1644⟩,⟨Z2679,Z7301,Z2679,Z2679⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,Z5175,Z1113,Z1113⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6319,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2935 121),Z7479,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4827 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1355,(R Z5378 u36 36),Z1355,Z1355⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,⟨Z3181,Z7681,Z3181,Z3181⟩⟩,⟨⟨(R Z720 u74 74),Z4935,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1522,(R Z5613 u36 36),Z1522,Z1522⟩,⟨Z2571,(R Z6950 u6 6),Z2571,Z2571⟩,Z3314⟩,⟨⟨Z905,Z5040,Z905,Z905⟩,⟨(R u98 Z1753 98),Z5849,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2698,Z7339,Z2698,Z2698⟩,Z3602⟩⟩,⟨⟨⟨Z186,Z3891,Z186,Z186⟩,⟨Z1138,Z5201,Z1138,Z1138⟩,⟨Z2222,Z6522,Z2222,Z2222⟩,⟨(R u121 Z2975 121),Z7516,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4860 u8 8) u36 36),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1390 91),Z5403,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,Z6831,Z2435,Z2435⟩,⟨Z3209,Z7720,Z3209,Z3209⟩⟩,⟨⟨(R u71 Z770 71),Z4953,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1544,(R Z5713 u36 36),Z1544,Z1544⟩,⟨Z2604,(R Z6984 u6 6),Z2604,Z2604⟩,Z3412⟩,⟨⟨Z934,Z5062,Z934,Z934⟩,⟨Z1811,Z5968,Z1811,Z1811⟩,⟨Z2797,Z7372,Z2797,Z2797⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3752,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1011,Z5090,Z1011,Z1011⟩,⟨(R u37 Z1959 37),(R Z6056 u6 6),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2877,Z7425,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z381 71),(R Z4746 u8 8),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R Z1224 u8 8),Z5314,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 (R u101 Z2316 101) 109),(R Z6720 u6 6),(R u109 (R u101 Z2316 101) 109),(R u109 (R u101 Z2316 101) 109)⟩,⟨Z3074,Z7558,Z3074,Z3074⟩⟩,⟨⟨Z647,(R Z4898 u8 8),Z647,Z647⟩,⟨(R u91 Z1428 91),Z5478,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,Z6873,Z2455,Z2455⟩,⟨Z3274,Z7793,Z3274,Z3274⟩⟩,⟨⟨Z809,Z4987,Z809,Z809⟩,⟨Z1608,(R Z5768 u36 36),Z1608,Z1608⟩,⟨Z2662,(R Z7026 u6 6),Z2662,Z2662⟩,Z3486⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3813,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1040,Z5139,Z1040,Z1040⟩,⟨(R (R Z2060 u102 102) u103 103),(R Z6091 u6 6),(R (R Z2060 u102 102) u103 103),(R (R Z2060 u102 102) u103 103)⟩,⟨Z2898,Z7457,Z2898,Z2898⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4793 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5360,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u109 Z2358 109),Z6775,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u121 (R u109 Z3137 109) 121),Z7659,(R u121 (R u109 Z3137 109) 121),(R u121 (R u109 Z3137 109) 121)⟩⟩,⟨⟨Z687,Z4915,Z687,Z687⟩,⟨Z1508,(R Z5569 u87 87),Z1508,Z1508⟩,⟨(R u57 Z2490 57),(R Z6932 u6 6),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3294,Z7845,Z3294,Z3294⟩⟩,⟨⟨Z830,Z5021,Z830,Z830⟩,⟨Z1650,Z5817,Z1650,Z1650⟩,⟨Z2684,Z7306,Z2684,Z2684⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1125 85),Z5179,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6380,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2941 121),Z7485,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z534,(R Z4838 u8 8),Z534,Z534⟩,⟨(R u27 Z1364 27),Z5386,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2406 u45 45),Z6801,(R Z2406 u45 45),(R Z2406 u45 45)⟩,⟨Z3195,Z7697,Z3195,Z3195⟩⟩,⟨⟨Z724,Z4940,Z724,Z724⟩,⟨Z1529,Z5648,Z1529,Z1529⟩,⟨Z2578,(R Z6955 u6 6),Z2578,Z2578⟩,Z3319⟩,⟨⟨Z910,Z5044,Z910,Z910⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5853,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R (R Z2722 u21 21) u55 55),Z7345,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩,Z3614⟩⟩,⟨⟨⟨Z190,(R Z4575 u36 36),Z190,Z190⟩,⟨Z1147,Z5215,Z1147,Z1147⟩,⟨(R u44 Z2229 44),Z6570,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2979 121),Z7521,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4865 u8 8) u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1394,Z5408,Z1394,Z1394⟩,⟨Z2439,Z6836,Z2439,Z2439⟩,⟨(R Z3236 u55 55),Z7726,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z780,Z4959,Z780,Z780⟩,⟨(R u27 Z1554 27),Z5732,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u119 Z2621 119),(R Z6989 u6 6),(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3420⟩,⟨⟨(R u27 Z951 27),Z5069,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1815 u97 97),Z5988,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7385,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z5100,Z1025,Z1025⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6070 u6 6),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u119 Z2886 119),Z7430,(R u119 Z2886 119),(R u119 Z2886 119)⟩⟩,⟨⟨(R u71 Z385 71),(R Z4757 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1239,Z5321,Z1239,Z1239⟩,⟨(R u109 Z2325 109),(R Z6726 u6 6),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3099 u108 108),Z7634,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4902 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1469 u21 21),Z5492,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2470,Z6878,Z2470,Z2470⟩,⟨Z3278,Z7805,Z3278,Z3278⟩⟩,⟨⟨Z814,Z4996,Z814,Z814⟩,⟨Z1622,(R Z5774 u36 36),Z1622,Z1622⟩,⟨(R Z2671 u36 36),(R Z7031 u6 6),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),Z5146,(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117)⟩,⟨(R u121 (R u109 Z2096 109) 121),Z6234,(R u121 (R u109 Z2096 109) 121),(R u121 (R u109 Z2096 109) 121)⟩,⟨Z2902,Z7463,Z2902,Z2902⟩⟩,⟨⟨(R u10 Z472 10),(R Z4802 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5369,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2367,Z6782,Z2367,Z2367⟩,⟨(R u121 (R u109 Z3150 109) 121),Z7664,(R u121 (R u109 Z3150 109) 121),(R u121 (R u109 Z3150 109) 121)⟩⟩,⟨⟨Z705,Z4919,Z705,Z705⟩,⟨Z1513,(R Z5588 u36 36),Z1513,Z1513⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z6938 u6 6),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3299⟩,⟨⟨(R u65 Z866 65),Z5029,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1654,Z5829,Z1654,Z1654⟩,⟨Z2688,Z7314,Z2688,Z2688⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3874,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1129 85),Z5187,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2177 44),Z6452,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2945 121),Z7504,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4849 u8 8) u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),Z5393,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2414,Z6820,Z2414,Z2414⟩,⟨Z3200,Z7702,Z3200,Z3200⟩⟩,⟨⟨(R u71 Z752 71),Z4944,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1535,Z5687,Z1535,Z1535⟩,⟨(R u98 Z2583 98),(R Z6973 u6 6),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3339⟩,⟨⟨Z920,Z5051,Z920,Z920⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨Z2764,Z7350,Z2764,Z2764⟩,Z3619⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4733 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1173 u7 7) u55 55),(R Z5231 u87 87),(R (R Z1173 u7 7) u55 55),(R (R Z1173 u7 7) u55 55)⟩,⟨(R u44 Z2236 44),Z6584,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7535,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4874 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1399 27),Z5416,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2443,Z6851,Z2443,Z2443⟩,⟨(R u119 Z3257 119),Z7770,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z789,(R Z4967 u87 87),Z789,Z789⟩,⟨(R u27 Z1564 27),Z5737,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u119 Z2632 119),(R Z7004 u6 6),(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3445⟩,⟨⟨(R u91 Z982 91),(R Z5074 u87 87),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1848 98),Z6000,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u119 (R (R Z2854 u87 87) u117 117) 119),Z7391,(R u119 (R (R Z2854 u87 87) u117 117) 119),(R u119 (R (R Z2854 u87 87) u117 117) 119)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z5117 u36 36),Z1030,Z1030⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z6079 u6 6),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u119 Z2890 119),Z7436,(R u119 Z2890 119),(R u119 Z2890 119)⟩⟩,⟨⟨(R u71 Z389 71),(R Z4777 u8 8),(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1244,(R Z5327 u87 87),Z1244,Z1244⟩,⟨Z2345,Z6764,Z2345,Z2345⟩,⟨(R Z3103 u108 108),Z7639,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4907 u87 87),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1496,(R Z5525 u87 87),Z1496,Z1496⟩,⟨Z2477,(R Z6920 u6 6),Z2477,Z2477⟩,⟨Z3282,Z7811,Z3282,Z3282⟩⟩,⟨⟨Z818,Z5005,Z818,Z818⟩,⟨Z1631,(R Z5780 u36 36),Z1631,Z1631⟩,⟨Z2675,Z7295,Z2675,Z2675⟩,Z3540⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3832,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1095,(R Z5155 u36 36),Z1095,Z1095⟩,⟨Z2117,Z6313,Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z7474,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4810 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u10 Z1324 10),(R Z5374 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2381 u102 102),Z6788,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3173,Z7675,Z3173,Z3173⟩⟩,⟨⟨Z713,Z4930,Z713,Z713⟩,⟨Z1517,(R Z5598 u36 36),Z1517,Z1517⟩,⟨Z2556,(R Z6943 u6 6),Z2556,Z2556⟩,Z3310⟩,⟨⟨Z894,Z5036,Z894,Z894⟩,⟨Z1658,Z5843,Z1658,Z1658⟩,⟨Z2692,Z7334,Z2692,Z2692⟩,Z3593⟩⟩,⟨⟨⟨Z176,Z3882,Z176,Z176⟩,⟨Z1134,Z5192,Z1134,Z1134⟩,⟨(R Z2217 u108 108),Z6476,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2953 57),Z7509,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4855 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z5399,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u109 Z2421 109),Z6825,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3205,Z7708,Z3205,Z3205⟩⟩,⟨⟨(R u71 Z761 71),Z4948,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1540,Z5699,Z1540,Z1540⟩,⟨(R u98 Z2587 98),(R Z6978 u6 6),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3353⟩,⟨⟨Z930,Z5055,Z930,Z930⟩,⟨(R Z1789 u36 36),Z5872,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2779 u38 38),Z7366,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4738 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1203,Z5244,Z1203,Z1203⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6612,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7541,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,(R Z4881 u8 8),Z618,Z618⟩,⟨(R u27 Z1404 27),Z5439,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2447 44),Z6857,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3266,Z7775,Z3266,Z3266⟩⟩,⟨⟨(R Z801 u8 8),(R Z4978 u87 87),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),Z5750,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2648,(R Z7010 u6 6),Z2648,Z2648⟩,Z3463⟩,⟨⟨Z999,Z5080,Z999,Z999⟩,⟨(R u98 Z1856 98),Z6014,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2859,Z7402,Z2859,Z2859⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,Z5085,Z1006,Z1006⟩,⟨(R u37 Z1880 37),(R Z6044 u6 6),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2874,Z7408,Z2874,Z2874⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R Z4743 u8 8),(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103)⟩,⟨Z1212,Z5305,Z1212,Z1212⟩,⟨(R u109 (R u101 Z2310 101) 109),(R Z6716 u6 6),(R u109 (R u101 Z2310 101) 109),(R u109 (R u101 Z2310 101) 109)⟩,⟨(R u44 Z3066 44),Z7554,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z643 u45 45),(R Z4887 u8 8),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u91 Z1425 91),(R Z5469 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2452 44),Z6869,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3271,Z7787,Z3271,Z3271⟩⟩,⟨⟨Z806,Z4984,Z806,Z806⟩,⟨(R u91 Z1592 91),(R Z5761 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2656,(R Z7022 u6 6),Z2656,Z2656⟩,Z3472⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3805,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1037,Z5125,Z1037,Z1037⟩,⟨Z2057,(R Z6088 u6 6),Z2057,Z2057⟩,⟨(R u119 Z2895 119),Z7453,(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨Z395,(R Z4790 u8 8),Z395,Z395⟩,⟨(R Z1250 u87 87),Z5349,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R (R Z2354 u38 38) u45 45),Z6771,(R (R Z2354 u38 38) u45 45),(R (R Z2354 u38 38) u45 45)⟩,⟨(R u57 Z3116 57),Z7655,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z681,Z4912,Z681,Z681⟩,⟨Z1505,(R (R Z5548 u36 36) u87 87),Z1505,Z1505⟩,⟨Z2485,(R Z6927 u6 6),Z2485,Z2485⟩,⟨Z3291,Z7837,Z3291,Z3291⟩⟩,⟨⟨Z826,(R Z5017 u36 36),Z826,Z826⟩,⟨Z1645,Z5798,Z1645,Z1645⟩,⟨Z2680,Z7302,Z2680,Z2680⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1122 85),Z5176,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6348,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u121 Z2937 121),Z7480,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4831 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1356 u74 74),(R Z5379 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2402,Z6797,Z2402,Z2402⟩,⟨Z3183,Z7682,Z3183,Z3183⟩⟩,⟨⟨Z721,Z4937,Z721,Z721⟩,⟨Z1524,Z5628,Z1524,Z1524⟩,⟨(R u98 Z2573 98),(R Z6951 u6 6),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3315⟩,⟨⟨Z906,Z5041,Z906,Z906⟩,⟨(R u98 Z1754 98),Z5850,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2699,Z7340,Z2699,Z2699⟩,Z3603⟩⟩,⟨⟨⟨Z187,Z4093,Z187,Z187⟩,⟨Z1139,Z5204,Z1139,Z1139⟩,⟨(R u44 Z2224 44),Z6524,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2976 121),Z7517,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4861 u8 8) u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1391 91),Z5404,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2436 44),Z6833,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3210,Z7722,Z3210,Z3210⟩⟩,⟨⟨Z773,Z4955,Z773,Z773⟩,⟨Z1546,(R Z5714 u36 36),Z1546,Z1546⟩,⟨(R Z2616 u55 55),(R Z6986 u6 6),(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3413⟩,⟨⟨Z935,Z5065,Z935,Z935⟩,⟨(R (R Z1812 u97 97) u103 103),Z5972,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2800 u102 102) u117 117),Z7373,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1016,Z5091,Z1016,Z1016⟩,⟨(R u37 Z1960 37),(R Z6060 u6 6),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2878,Z7426,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z382 71),(R Z4747 u8 8),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R Z1225 u8 8),Z5316,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 (R u101 Z2317 101) 109),(R Z6722 u6 6),(R u109 (R u101 Z2317 101) 109),(R u109 (R u101 Z2317 101) 109)⟩,⟨Z3091,Z7560,Z3091,Z3091⟩⟩,⟨⟨(R u109 Z648 109),(R Z4899 u8 8),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u91 Z1429 91),Z5485,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2463,Z6874,Z2463,Z2463⟩,⟨Z3275,Z7795,Z3275,Z3275⟩⟩,⟨⟨Z811,Z4988,Z811,Z811⟩,⟨Z1614,(R Z5770 u36 36),Z1614,Z1614⟩,⟨Z2665,(R Z7027 u6 6),Z2665,Z2665⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3814,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,Z5141,Z1041,Z1041⟩,⟨(R (R Z2061 u102 102) u103 103),(R Z6092 u6 6),(R (R Z2061 u102 102) u103 103),(R (R Z2061 u102 102) u103 103)⟩,⟨Z2899,Z7458,Z2899,Z2899⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4795 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5363 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u109 Z2359 109),Z6776,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u121 Z3138 121),Z7661,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4916,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1509,(R Z5570 u87 87),Z1509,Z1509⟩,⟨(R u57 Z2503 57),(R Z6934 u6 6),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3295,Z7847,Z3295,Z3295⟩⟩,⟨⟨(R Z852 u21 21),Z5022,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1651,Z5819,Z1651,Z1651⟩,⟨Z2685,Z7308,Z2685,Z2685⟩,Z3568⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u85 Z1126 85),Z5180,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2170,Z6386,Z2170,Z2170⟩,⟨(R u121 Z2942 121),Z7487,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4842 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1377 27),Z5387,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2407,Z6802,Z2407,Z2407⟩,⟨Z3196,Z7699,Z3196,Z3196⟩⟩,⟨⟨Z728,Z4941,Z728,Z728⟩,⟨Z1531,Z5656,Z1531,Z1531⟩,⟨(R u98 Z2579 98),(R Z6956 u6 6),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3321⟩,⟨⟨Z913,Z5047,Z913,Z913⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5854,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2753,Z7347,Z2753,Z2753⟩,Z3615⟩⟩,⟨⟨⟨Z191,Z4621,Z191,Z191⟩,⟨(R (R Z1170 u21 21) u55 55),Z5218,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u44 Z2230 44),Z6572,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2980 121),Z7531,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z596,(R Z4868 u8 8),Z596,Z596⟩,⟨(R u27 Z1395 27),Z5409,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2440 44),Z6838,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u119 Z3239 119),Z7727,(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩,⟨⟨Z781,Z4962,Z781,Z781⟩,⟨(R u27 Z1558 27),Z5734,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2623,(R Z6991 u6 6),Z2623,Z2623⟩,Z3427⟩,⟨⟨(R u27 Z954 27),Z5070,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5994,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7387,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1026,(R Z5104 u87 87),Z1026,Z1026⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6072 u6 6),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u119 Z2887 119),Z7431,(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨(R u71 Z386 71),(R Z4761 u8 8),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1241,Z5323,Z1241,Z1241⟩,⟨Z2329,(R Z6727 u6 6),Z2329,Z2329⟩,⟨Z3100,Z7635,Z3100,Z3100⟩⟩,⟨⟨(R u109 Z663 109),(R Z4903 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u85 Z1475 85),Z5495,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2471,Z6882,Z2471,Z2471⟩,⟨Z3279,Z7807,Z3279,Z3279⟩⟩,⟨⟨Z815,Z4997,Z815,Z815⟩,⟨Z1626,(R Z5775 u36 36),Z1626,Z1626⟩,⟨(R Z2672 u36 36),(R Z7033 u6 6),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),Z5147,(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117)⟩,⟨(R u121 Z2100 121),Z6235,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2911,Z7464,Z2911,Z2911⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z4803 u8 8) u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5370,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2368,Z6784,Z2368,Z2368⟩,⟨Z3158,Z7666,Z3158,Z3158⟩⟩,⟨⟨Z706,Z4921,Z706,Z706⟩,⟨Z1514,Z5591,Z1514,Z1514⟩,⟨Z2541,(R Z6940 u6 6),Z2541,Z2541⟩,Z3303⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5030,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1655,Z5832,Z1655,Z1655⟩,⟨Z2689,Z7316,Z2689,Z2689⟩,Z3578⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3875,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1130 85),Z5188,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 Z2179 44),Z6460,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2946,Z7506,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z550 91),(R Z4850 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),Z5394,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2415,Z6821,Z2415,Z2415⟩,⟨Z3201,Z7704,Z3201,Z3201⟩⟩,⟨⟨(R u71 Z755 71),Z4945,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1536,Z5688,Z1536,Z1536⟩,⟨(R u98 Z2584 98),(R Z6974 u6 6),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3341⟩,⟨⟨Z921,Z5052,Z921,Z921⟩,⟨(R Z1786 u36 36),Z5869,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2766,Z7362,Z2766,Z2766⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z4735 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R (R Z1174 u7 7) u21 21) u55 55),Z5235,(R (R (R Z1174 u7 7) u21 21) u55 55),(R (R (R Z1174 u7 7) u21 21) u55 55)⟩,⟨(R u44 Z2239 44),Z6592,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7536,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4876 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1400 27),Z5417,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2444,Z6852,Z2444,Z2444⟩,⟨Z3260,Z7771,Z3260,Z3260⟩⟩,⟨⟨(R Z798 u8 8),(R Z4972 u87 87),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1565 27),Z5747,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u119 Z2639 119),(R Z7005 u6 6),(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3446⟩,⟨⟨(R Z985 u87 87),Z5075,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1850,Z6008,Z1850,Z1850⟩,⟨(R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119),Z7392,(R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119),(R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3792,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1031,Z5119,Z1031,Z1031⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6080 u6 6),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u119 Z2891 119),Z7439,(R u119 Z2891 119),(R u119 Z2891 119)⟩⟩,⟨⟨Z390,(R Z4780 u8 8),Z390,Z390⟩,⟨Z1245,(R Z5333 u87 87),Z1245,Z1245⟩,⟨Z2348,Z6765,Z2348,Z2348⟩,⟨Z3105,Z7640,Z3105,Z3105⟩⟩,⟨⟨Z674,Z4908,Z674,Z674⟩,⟨Z1500,(R Z5529 u87 87),Z1500,Z1500⟩,⟨Z2481,(R Z6921 u6 6),Z2481,Z2481⟩,⟨Z3283,Z7812,Z3283,Z3283⟩⟩,⟨⟨Z819,Z5008,Z819,Z819⟩,⟨Z1632,(R Z5783 u36 36),Z1632,Z1632⟩,⟨Z2676,Z7296,Z2676,Z2676⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1106,Z5170,Z1106,Z1106⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6315,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 Z2932 121),Z7475,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4815 u8 8) u87 87),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1329,(R Z5375 u36 36),Z1329,Z1329⟩,⟨Z2382,Z6789,Z2382,Z2382⟩,⟨Z3174,Z7677,Z3174,Z3174⟩⟩,⟨⟨Z717,Z4931,Z717,Z717⟩,⟨Z1518,Z5601,Z1518,Z1518⟩,⟨(R Z2565 u34 34),(R Z6945 u6 6),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3311⟩,⟨⟨Z898,Z5037,Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5845,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2693,Z7335,Z2693,Z2693⟩,Z3596⟩⟩,⟨⟨⟨Z182,Z3884,Z182,Z182⟩,⟨Z1135,(R Z5194 u87 87),Z1135,Z1135⟩,⟨(R Z2219 u108 108),Z6500,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2955 57),Z7511,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4856 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),Z5400,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u109 Z2424 109),Z6826,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3206,Z7709,Z3206,Z3206⟩⟩,⟨⟨(R u71 Z764 71),Z4949,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1541,(R Z5709 u36 36),Z1541,Z1541⟩,⟨Z2589,(R Z6979 u6 6),Z2589,Z2589⟩,Z3355⟩,⟨⟨Z931,Z5056,Z931,Z931⟩,⟨Z1791,(R Z5954 u6 6),Z1791,Z1791⟩,⟨Z2790,Z7367,Z2790,Z2790⟩,Z3647⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4739 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1205,Z5245,Z1205,Z1205⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6620,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7542,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z621,(R Z4882 u8 8),Z621,Z621⟩,⟨(R u91 Z1421 91),Z5441,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2448 44),Z6858,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3267,Z7782,Z3267,Z3267⟩⟩,⟨⟨(R Z802 u8 8),Z4979,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),Z5751,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2649,(R Z7011 u6 6),Z2649,Z2649⟩,Z3465⟩,⟨⟨Z1001,Z5081,Z1001,Z1001⟩,⟨(R u98 Z1857 98),Z6016,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2870,Z7403,Z2870,Z2870⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1008,Z5086,Z1008,Z1008⟩,⟨(R u37 Z1881 37),(R Z6046 u6 6),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2875,Z7410,Z2875,Z2875⟩⟩,⟨⟨(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),(R Z4744 u8 8),(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103)⟩,⟨Z1216,Z5307,Z1216,Z1216⟩,⟨(R u109 (R u101 Z2311 101) 109),(R Z6717 u6 6),(R u109 (R u101 Z2311 101) 109),(R u109 (R u101 Z2311 101) 109)⟩,⟨(R u44 Z3069 44),Z7556,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z644 u45 45),(R Z4890 u8 8),(R Z644 u45 45),(R Z644 u45 45)⟩,⟨(R u91 Z1426 91),(R Z5470 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2453 44),Z6870,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3272,Z7788,Z3272,Z3272⟩⟩,⟨⟨Z807,Z4985,Z807,Z807⟩,⟨(R u91 Z1598 91),(R Z5764 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2658,(R Z7023 u6 6),Z2658,Z2658⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z5136,Z1038,Z1038⟩,⟨(R (R Z2058 u102 102) u103 103),(R Z6089 u6 6),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2896,Z7455,Z2896,Z2896⟩⟩,⟨⟨Z405,(R Z4791 u8 8),Z405,Z405⟩,⟨(R Z1251 u87 87),Z5356,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R Z2355 u38 38),Z6773,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3118 57),Z7656,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u10 Z683 10),Z4913,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1506,(R Z5567 u87 87),Z1506,Z1506⟩,⟨(R Z2486 u108 108),(R Z6928 u6 6),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3292,Z7839,Z3292,Z3292⟩⟩,⟨⟨Z828,(R Z5018 u36 36),Z828,Z828⟩,⟨Z1648,Z5799,Z1648,Z1648⟩,⟨Z2682,Z7303,Z2682,Z2682⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1123 85),Z5177,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u98 Z2148 98),Z6368,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2939 121),Z7482,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4834 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1357 u74 74),Z5382,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2403 u45 45),Z6798,(R Z2403 u45 45),(R Z2403 u45 45)⟩,⟨Z3186,Z7684,Z3186,Z3186⟩⟩,⟨⟨(R Z722 u74 74),(R Z4938 u87 87),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1526,Z5636,Z1526,Z1526⟩,⟨Z2574,(R Z6953 u6 6),Z2574,Z2574⟩,Z3316⟩,⟨⟨Z908,Z5042,Z908,Z908⟩,⟨(R u98 Z1758 98),Z5851,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u37 Z2706 37),Z7342,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3604⟩⟩,⟨⟨⟨Z188,Z4095,Z188,Z188⟩,⟨Z1140,Z5205,Z1140,Z1140⟩,⟨(R u44 Z2226 44),Z6530,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2977 121),Z7518,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4863 u8 8) u36 36),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1392 91),Z5405,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2437,Z6834,Z2437,Z2437⟩,⟨Z3211,Z7723,Z3211,Z3211⟩⟩,⟨⟨Z777,Z4957,Z777,Z777⟩,⟨Z1547,(R Z5715 u36 36),Z1547,Z1547⟩,⟨(R Z2619 u55 55),(R Z6987 u6 6),(R Z2619 u55 55),(R Z2619 u55 55)⟩,Z3415⟩,⟨⟨(R u27 Z941 27),Z5066,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5976,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2801 u117 117),Z7374,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,Z5095,Z1019,Z1019⟩,⟨(R u37 Z1969 37),(R Z6066 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2879,Z7428,Z2879,Z2879⟩⟩,⟨⟨(R u71 Z383 71),(R Z4748 u8 8),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R Z1227 u8 8),(R Z5317 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 (R u101 Z2320 101) 109),(R Z6723 u6 6),(R u109 (R u101 Z2320 101) 109),(R u109 (R u101 Z2320 101) 109)⟩,⟨Z3093,Z7561,Z3093,Z3093⟩⟩,⟨⟨(R u109 Z654 109),(R Z4900 u8 8),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u91 Z1430 91),Z5490,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,Z6875,Z2464,Z2464⟩,⟨Z3276,Z7803,Z3276,Z3276⟩⟩,⟨⟨Z812,Z4994,Z812,Z812⟩,⟨Z1620,(R Z5771 u36 36),Z1620,Z1620⟩,⟨(R Z2668 u36 36),(R Z7028 u6 6),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3491⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3816,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1073 85),Z5144,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z2086 u45 45),(R Z6100 u6 6),(R Z2086 u45 45),(R Z2086 u45 45)⟩,⟨Z2900,Z7460,Z2900,Z2900⟩⟩,⟨⟨(R Z455 u74 74),(R Z4796 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5364,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u109 Z2361 109),Z6779,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u121 (R u109 Z3143 109) 121),Z7662,(R u121 (R u109 Z3143 109) 121),(R u121 (R u109 Z3143 109) 121)⟩⟩,⟨⟨Z699,Z4917,Z699,Z699⟩,⟨Z1510,(R Z5572 u87 87),Z1510,Z1510⟩,⟨(R u121 Z2516 121),(R Z6935 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3297,Z7850,Z3297,Z3297⟩⟩,⟨⟨(R u65 Z859 65),Z5025,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1652,Z5820,Z1652,Z1652⟩,⟨Z2686,Z7309,Z2686,Z2686⟩,Z3572⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3868,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1127 85),Z5184,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2172 44),Z6388,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2943 121),Z7501,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4845 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),Z5388,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u109 Z2411 109),Z6803,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3198,Z7700,Z3198,Z3198⟩⟩,⟨⟨(R Z746 u7 7),(R Z4942 u36 36),(R Z746 u7 7),(R Z746 u7 7)⟩,⟨Z1533,(R Z5665 u36 36),Z1533,Z1533⟩,⟨Z2580,(R Z6958 u6 6),Z2580,Z2580⟩,Z3323⟩,⟨⟨Z916,Z5048,Z916,Z916⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5857,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2754,Z7348,Z2754,Z2754⟩,Z3616⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4657,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R (R Z1171 u7 7) u21 21) u55 55),Z5221,(R (R (R Z1171 u7 7) u21 21) u55 55),(R (R (R Z1171 u7 7) u21 21) u55 55)⟩,⟨(R u44 Z2233 44),Z6580,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2981 121),Z7533,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z608,(R Z4869 u8 8),Z608,Z608⟩,⟨(R u27 Z1396 27),Z5412,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2441 44),Z6848,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u119 Z3245 119),Z7729,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨Z784,Z4963,Z784,Z784⟩,⟨(R u27 Z1559 27),Z5735,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u119 Z2626 119),(R Z7001 u6 6),(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3441⟩,⟨⟨(R u91 Z971 91),Z5071,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1845 98),Z5996,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u119 Z2837 119),Z7388,(R u119 Z2837 119),(R u119 Z2837 119)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,(R Z5111 u87 87),Z1028,Z1028⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6077 u6 6),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u119 Z2888 119),Z7433,(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R u71 Z387 71),(R Z4764 u8 8),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1242,Z5325,Z1242,Z1242⟩,⟨Z2341,(R Z6728 u6 6),Z2341,Z2341⟩,⟨(R Z3101 u108 108),Z7637,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z665 u69 69),Z4904,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1481 85),Z5504,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2475,(R Z6917 u6 6),Z2475,Z2475⟩,⟨Z3280,Z7808,Z3280,Z3280⟩⟩,⟨⟨Z816,Z4999,Z816,Z816⟩,⟨Z1628,(R Z5776 u36 36),Z1628,Z1628⟩,⟨(R Z2673 u36 36),(R Z7035 u6 6),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z5150 u36 36),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u121 (R u109 Z2102 109) 121),Z6236,(R u121 (R u109 Z2102 109) 121),(R u121 (R u109 Z2102 109) 121)⟩,⟨(R u57 Z2923 57),Z7465,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4805 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5371,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2371,Z6785,Z2371,Z2371⟩,⟨Z3166,Z7673,Z3166,Z3166⟩⟩,⟨⟨Z711,Z4924,Z711,Z711⟩,⟨Z1515,Z5595,Z1515,Z1515⟩,⟨Z2545,(R Z6941 u6 6),Z2545,Z2545⟩,Z3305⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5032,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1656,Z5833,Z1656,Z1656⟩,⟨Z2690,Z7317,Z2690,Z2690⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3879,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1131 85),Z5190,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2207,Z6464,Z2207,Z2207⟩,⟨(R u57 Z2949 57),Z7507,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4851 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),Z5397,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,Z6823,Z2418,Z2418⟩,⟨Z3202,Z7706,Z3202,Z3202⟩⟩,⟨⟨(R u71 Z758 71),Z4946,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1537,Z5691,Z1537,Z1537⟩,⟨Z2585,(R Z6976 u6 6),Z2585,Z2585⟩,Z3351⟩,⟨⟨Z922,Z5053,Z922,Z922⟩,⟨(R Z1787 u36 36),Z5870,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2776 u38 38),Z7364,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z4736 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1201,Z5240,Z1201,Z1201⟩,⟨(R u44 Z2242 44),Z6608,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7538,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4879 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1401 27),(R Z5424 u87 87),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2445,Z6853,Z2445,Z2445⟩,⟨Z3264,Z7772,Z3264,Z3264⟩⟩,⟨⟨(R Z799 u8 8),(R Z4976 u87 87),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),Z5748,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2644,(R Z7006 u6 6),Z2644,Z2644⟩,Z3447⟩,⟨⟨Z989,Z5077,Z989,Z989⟩,⟨Z1851,Z6010,Z1851,Z1851⟩,⟨(R u119 (R (R (R Z2856 u87 87) u103 103) u117 117) 119),Z7399,(R u119 (R (R (R Z2856 u87 87) u103 103) u117 117) 119),(R u119 (R (R (R Z2856 u87 87) u103 103) u117 117) 119)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z1033,Z5120,Z1033,Z1033⟩,⟨Z2054,(R Z6082 u6 6),Z2054,Z2054⟩,⟨(R u119 Z2892 119),Z7440,(R u119 Z2892 119),(R u119 Z2892 119)⟩⟩,⟨⟨Z392,(R (R Z4785 u8 8) u87 87),Z392,Z392⟩,⟨Z1246,(R Z5342 u36 36),Z1246,Z1246⟩,⟨(R (R Z2350 u38 38) u45 45),Z6767,(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,⟨(R u57 Z3106 57),Z7642,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z675,Z4909,Z675,Z675⟩,⟨Z1501,(R Z5535 u87 87),Z1501,Z1501⟩,⟨(R Z2482 u108 108),(R Z6923 u6 6),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3284,Z7816,Z3284,Z3284⟩⟩,⟨⟨Z820,(R Z5012 u36 36),Z820,Z820⟩,⟨Z1635,(R Z5784 u36 36),Z1635,Z1635⟩,⟨Z2677,Z7298,Z2677,Z2677⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3837,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z5173,Z1108,Z1108⟩,⟨(R u10 Z2124 10),Z6316,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2933 121),Z7476,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z4822 u8 8) u87 87),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1348,(R Z5376 u36 36),Z1348,Z1348⟩,⟨Z2387,Z6790,Z2387,Z2387⟩,⟨Z3175,Z7678,Z3175,Z3175⟩⟩,⟨⟨(R Z718 u74 74),Z4932,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1519,Z5606,Z1519,Z1519⟩,⟨Z2568,(R Z6947 u6 6),Z2568,Z2568⟩,Z3312⟩,⟨⟨Z901,Z5038,Z901,Z901⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5847,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2695,Z7337,Z2695,Z2695⟩,Z3598⟩⟩,⟨⟨⟨Z184,Z3886,Z184,Z184⟩,⟨Z1136,Z5197,Z1136,Z1136⟩,⟨(R Z2220 u108 108),Z6502,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2973 121),Z7513,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z565,(R Z4857 u8 8),Z565,Z565⟩,⟨(R u91 Z1388 91),Z5401,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2427,Z6828,Z2427,Z2427⟩,⟨Z3207,Z7711,Z3207,Z3207⟩⟩,⟨⟨(R u71 Z765 71),Z4950,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1542,(R Z5710 u36 36),Z1542,Z1542⟩,⟨Z2594,(R Z6981 u6 6),Z2594,Z2594⟩,Z3357⟩,⟨⟨Z932,Z5060,Z932,Z932⟩,⟨Z1799,(R Z5956 u6 6),Z1799,Z1799⟩,⟨Z2792,Z7369,Z2792,Z2792⟩,Z3649⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u87 87),(R Z4740 u8 8),(R (R u71 (R Z347 u69 69) 71) u87 87),(R (R u71 (R Z347 u69 69) 71) u87 87)⟩,⟨Z1206,Z5264,Z1206,Z1206⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6660,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7543,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z639,(R Z4883 u8 8),Z639,Z639⟩,⟨(R u91 Z1422 91),Z5457,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,Z6859,Z2449,Z2449⟩,⟨Z3268,Z7783,Z3268,Z3268⟩⟩,⟨⟨(R Z803 u8 8),Z4980,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1585 91),Z5752,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2651,(R Z7012 u6 6),Z2651,Z2651⟩,Z3469⟩,⟨⟨Z1002,Z5082,Z1002,Z1002⟩,⟨(R u98 Z1860 98),Z6020,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2871,Z7405,Z2871,Z2871⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1009,Z5089,Z1009,Z1009⟩,⟨(R (R (R u37 Z1888 37) u38 38) u45 45),(R Z6048 u6 6),(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R (R u37 Z1888 37) u38 38) u45 45)⟩,⟨Z2876,Z7423,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z380 71),(R Z4745 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1219,(R Z5313 u87 87),Z1219,Z1219⟩,⟨(R u109 (R u101 Z2313 101) 109),(R Z6719 u6 6),(R u109 (R u101 Z2313 101) 109),(R u109 (R u101 Z2313 101) 109)⟩,⟨(R u44 Z3072 44),Z7557,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z645,(R Z4894 u8 8),Z645,Z645⟩,⟨(R u91 Z1427 91),Z5473,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2454 44),Z6871,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3273,Z7791,Z3273,Z3273⟩⟩,⟨⟨Z808,Z4986,Z808,Z808⟩,⟨Z1606,(R Z5765 u36 36),Z1606,Z1606⟩,⟨Z2660,(R Z7024 u6 6),Z2660,Z2660⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,(R Z5138 u36 36),Z1039,Z1039⟩,⟨(R (R Z2059 u102 102) u103 103),(R Z6090 u6 6),(R (R Z2059 u102 102) u103 103),(R (R Z2059 u102 102) u103 103)⟩,⟨Z2897,Z7456,Z2897,Z2897⟩⟩,⟨⟨Z406,(R Z4792 u8 8),Z406,Z406⟩,⟨(R Z1252 u87 87),Z5359,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u109 Z2356 109),Z6774,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u121 Z3132 121),Z7657,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4914,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1507,(R Z5568 u87 87),Z1507,Z1507⟩,⟨(R Z2487 u108 108),(R Z6929 u6 6),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3293,Z7843,Z3293,Z3293⟩⟩,⟨⟨Z829,(R Z5019 u36 36),Z829,Z829⟩,⟨Z1649,Z5811,Z1649,Z1649⟩,⟨Z2683,Z7304,Z2683,Z2683⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1124 85),Z5178,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z2160 98),Z6378,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2940 121),Z7483,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4836 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1358 u74 74),Z5383,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2404 u45 45),Z6800,(R Z2404 u45 45),(R Z2404 u45 45)⟩,⟨Z3192,Z7686,Z3192,Z3192⟩⟩,⟨⟨(R Z723 u74 74),Z4939,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1528,Z5644,Z1528,Z1528⟩,⟨(R u98 Z2577 98),(R Z6954 u6 6),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3317⟩,⟨⟨Z909,Z5043,Z909,Z909⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5852,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u37 Z2708 37),Z7344,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3613⟩⟩,⟨⟨⟨Z189,(R Z4573 u36 36),Z189,Z189⟩,⟨Z1141,Z5211,Z1141,Z1141⟩,⟨(R u44 Z2227 44),Z6532,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2978 121),Z7519,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4864 u8 8) u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1393 91),Z5406,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2438,Z6835,Z2438,Z2438⟩,⟨(R Z3233 u55 55),Z7724,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z778,Z4958,Z778,Z778⟩,⟨Z1552,Z5725,Z1552,Z1552⟩,⟨(R Z2620 u55 55),(R Z6988 u6 6),(R Z2620 u55 55),(R Z2620 u55 55)⟩,Z3417⟩,⟨⟨(R u27 Z945 27),Z5067,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5984,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2802 u102 102) u117 117),Z7376,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z5098,Z1022,Z1022⟩,⟨Z2011,(R Z6068 u6 6),Z2011,Z2011⟩,⟨(R Z2884 u55 55),Z7429,(R Z2884 u55 55),(R Z2884 u55 55)⟩⟩,⟨⟨(R u71 Z384 71),(R Z4749 u8 8),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1238,Z5320,Z1238,Z1238⟩,⟨(R u109 (R u101 Z2322 101) 109),(R Z6725 u6 6),(R u109 (R u101 Z2322 101) 109),(R u109 (R u101 Z2322 101) 109)⟩,⟨Z3096,Z7563,Z3096,Z3096⟩⟩,⟨⟨Z656,(R Z4901 u8 8),Z656,Z656⟩,⟨Z1447,Z5491,Z1447,Z1447⟩,⟨Z2469,Z6877,Z2469,Z2469⟩,⟨Z3277,Z7804,Z3277,Z3277⟩⟩,⟨⟨Z813,Z4995,Z813,Z813⟩,⟨Z1621,(R Z5772 u36 36),Z1621,Z1621⟩,⟨(R Z2670 u36 36),(R Z7030 u6 6),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3493⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3817,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u87 87),Z5145,(R (R u85 (R Z1089 u69 69) 85) u87 87),(R (R u85 (R Z1089 u69 69) 85) u87 87)⟩,⟨(R u121 Z2093 121),Z6233,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2901,Z7462,Z2901,Z2901⟩⟩,⟨⟨(R u10 Z471 10),(R Z4800 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5366,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u109 Z2362 109),Z6781,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u121 Z3144 121),Z7663,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z700,Z4918,Z700,Z700⟩,⟨Z1512,(R Z5579 u87 87),Z1512,Z1512⟩,⟨(R u121 Z2529 121),(R Z6937 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3298⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5026,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1653,Z5824,Z1653,Z1653⟩,⟨Z2687,Z7311,Z2687,Z2687⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3873,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1128 85),Z5185,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2175 44),Z6450,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2944 121),Z7503,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4847 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),Z5390,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u109 Z2412 109),Z6818,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3199,Z7701,Z3199,Z3199⟩⟩,⟨⟨Z747,Z4943,Z747,Z747⟩,⟨Z1534,(R Z5669 u36 36),Z1534,Z1534⟩,⟨(R u98 Z2581 98),(R Z6971 u6 6),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3326⟩,⟨⟨Z918,Z5049,Z918,Z918⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5858,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2758,Z7349,Z2758,Z2758⟩,Z3617⟩⟩,⟨⟨⟨Z287,Z4659,Z287,Z287⟩,⟨(R (R (R Z1172 u7 7) u21 21) u55 55),(R Z5224 u87 87),(R (R (R Z1172 u7 7) u21 21) u55 55),(R (R (R Z1172 u7 7) u21 21) u55 55)⟩,⟨(R u44 Z2235 44),Z6582,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2982 121),Z7534,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4873 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),Z5413,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2442 44),Z6850,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u119 Z3246 119),Z7731,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨Z787,Z4964,Z787,Z787⟩,⟨(R u27 Z1560 27),Z5736,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u119 Z2627 119),(R Z7003 u6 6),(R u119 Z2627 119),(R u119 Z2627 119)⟩,Z3443⟩,⟨⟨(R u91 Z977 91),Z5073,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1847 98),Z5998,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u119 (R (R Z2853 u103 103) u117 117) 119),Z7389,(R u119 (R (R Z2853 u103 103) u117 117) 119),(R u119 (R (R Z2853 u103 103) u117 117) 119)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,Z5115,Z1029,Z1029⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6078 u6 6),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u119 Z2889 119),Z7435,(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨(R u71 Z388 71),(R Z4766 u8 8),(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z1243,Z5326,Z1243,Z1243⟩,⟨Z2342,(R Z6730 u6 6),Z2342,Z2342⟩,⟨(R Z3102 u108 108),Z7638,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z671,Z4905,Z671,Z671⟩,⟨(R u85 Z1482 85),(R Z5516 u87 87),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2476,(R Z6918 u6 6),Z2476,Z2476⟩,⟨Z3281,Z7809,Z3281,Z3281⟩⟩,⟨⟨Z817,Z5000,Z817,Z817⟩,⟨Z1629,(R Z5779 u36 36),Z1629,Z1629⟩,⟨Z2674,Z7293,Z2674,Z2674⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),(R Z5153 u36 36),(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117)⟩,⟨(R u121 Z2106 121),Z6248,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),Z7467,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4806 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1307,Z5372,Z1307,Z1307⟩,⟨Z2374,Z6787,Z2374,Z2374⟩,⟨Z3172,Z7674,Z3172,Z3172⟩⟩,⟨⟨Z712,Z4925,Z712,Z712⟩,⟨Z1516,Z5596,Z1516,Z1516⟩,⟨Z2554,(R Z6942 u6 6),Z2554,Z2554⟩,Z3308⟩,⟨⟨Z883,Z5033,Z883,Z883⟩,⟨Z1657,Z5839,Z1657,Z1657⟩,⟨Z2691,Z7332,Z2691,Z2691⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3881,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1133,Z5191,Z1133,Z1133⟩,⟨Z2214,Z6472,Z2214,Z2214⟩,⟨(R u57 Z2950 57),Z7508,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4852 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z5398,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u109 Z2420 109),Z6824,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3204,Z7707,Z3204,Z3204⟩⟩,⟨⟨(R u71 Z759 71),Z4947,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1539,Z5695,Z1539,Z1539⟩,⟨(R u98 Z2586 98),(R Z6977 u6 6),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3352⟩,⟨⟨Z924,Z5054,Z924,Z924⟩,⟨(R Z1788 u36 36),Z5871,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2777 u38 38),Z7365,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z4737 u8 8) u87 87),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1202,Z5241,Z1202,Z1202⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6610,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7540,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4880 u8 8),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),Z5432,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2446 44),Z6855,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3265,Z7773,Z3265,Z3265⟩⟩,⟨⟨Z800,(R Z4977 u87 87),Z800,Z800⟩,⟨(R u27 Z1570 27),Z5749,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2647,(R Z7008 u6 6),Z2647,Z2647⟩,Z3449⟩,⟨⟨Z995,Z5079,Z995,Z995⟩,⟨Z1854,Z6012,Z1854,Z1854⟩,⟨(R u119 (R (R (R Z2858 u87 87) u103 103) u117 117) 119),Z7400,(R u119 (R (R (R Z2858 u87 87) u103 103) u117 117) 119),(R u119 (R (R (R Z2858 u87 87) u103 103) u117 117) 119)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3795,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1035,Z5122,Z1035,Z1035⟩,⟨Z2055,(R Z6084 u6 6),Z2055,Z2055⟩,⟨(R u119 Z2893 119),Z7441,(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨Z393,(R Z4788 u8 8),Z393,Z393⟩,⟨Z1247,Z5347,Z1247,Z1247⟩,⟨(R (R Z2351 u38 38) u45 45),Z6768,(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,⟨(R u57 Z3110 57),Z7652,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4910,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1503,(R (R Z5543 u36 36) u87 87),Z1503,Z1503⟩,⟨(R Z2483 u108 108),(R Z6924 u6 6),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3285,Z7834,Z3285,Z3285⟩⟩,⟨⟨Z821,(R Z5013 u36 36),Z821,Z821⟩,⟨Z1641,Z5789,Z1641,Z1641⟩,⟨Z2678,Z7299,Z2678,Z2678⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3839,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1110,Z5174,Z1110,Z1110⟩,⟨(R u44 Z2129 44),Z6317,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2934 121),Z7478,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4826 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1354 u74 74),(R Z5377 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2390,Z6792,Z2390,Z2390⟩,⟨Z3178,Z7679,Z3178,Z3178⟩⟩,⟨⟨(R Z719 u74 74),Z4934,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1520,(R Z5610 u36 36),Z1520,Z1520⟩,⟨(R u98 Z2570 98),(R Z6948 u6 6),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3313⟩,⟨⟨Z904,Z5039,Z904,Z904⟩,⟨(R u98 Z1752 98),Z5848,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2696,Z7338,Z2696,Z2696⟩,Z3599⟩⟩,⟨⟨⟨Z185,Z3888,Z185,Z185⟩,⟨Z1137,(R Z5198 u36 36),Z1137,Z1137⟩,⟨(R Z2221 u108 108),Z6504,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2974 121),Z7514,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4858 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1389 91),Z5402,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2433 u103 103),Z6830,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3208,Z7718,Z3208,Z3208⟩⟩,⟨⟨(R u71 Z768 71),Z4951,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1543,(R Z5712 u36 36),Z1543,Z1543⟩,⟨Z2597,(R Z6983 u6 6),Z2597,Z2597⟩,Z3359⟩,⟨⟨Z933,Z5061,Z933,Z933⟩,⟨Z1801,Z5966,Z1801,Z1801⟩,⟨Z2794,Z7371,Z2794,Z2794⟩,Z3651⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R Z4741 u8 8) u36 36),(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨Z1208,Z5293,Z1208,Z1208⟩,⟨(R u109 (R u101 Z2304 101) 109),Z6676,(R u109 (R u101 Z2304 101) 109),(R u109 (R u101 Z2304 101) 109)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7552,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z640 u45 45),(R Z4885 u8 8),(R Z640 u45 45),(R Z640 u45 45)⟩,⟨(R u91 Z1423 91),Z5460,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2450,Z6860,Z2450,Z2450⟩,⟨Z3269,Z7784,Z3269,Z3269⟩⟩,⟨⟨Z804,(R Z4981 u36 36),Z804,Z804⟩,⟨(R u91 Z1586 91),(R Z5754 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2652,(R Z7013 u6 6),Z2652,Z2652⟩,Z3470⟩,⟨⟨Z1004,Z5083,Z1004,Z1004⟩,⟨Z1863,(R Z6041 u6 6),Z1863,Z1863⟩,⟨Z2872,Z7406,Z2872,Z2872⟩,Z3745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31342 ok31342)
