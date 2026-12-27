import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s20826 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 891790796242665484) (lf 155655) (lf 155655)) (node (lf 8388976669) (lf 1153049056546455588) (lf 8388976669) (lf 8388976669)) (lf 16040943843) (lf 3178861)) (node (node (lf 14631256222) (lf 1153030364848504844) (lf 14631256222) (lf 14631256222)) (lf 6376005711) (lf 132507192107241) (lf 8855247897879028072492)) (node (node (lf 12416589993) (lf 990869989521653774) (lf 12416589993) (lf 12416589993)) (lf 16846135515) (lf 2072701) (lf 9372026976508780085344)) (node (node (lf 132503030833321) (lf 87965493919776) (lf 132503030833321) (lf 132503030833321)) (lf 15504023779) (lf 3309861) (lf 129754385448980))) (node (node (node (lf 147337511141389) (lf 127550328307724) (lf 147337511141389) (lf 147337511141389)) (node (lf 17114325151) (lf 1062946276331094064) (lf 17114325151) (lf 17114325151)) (lf 130307497500845) (lf 3424627)) (node (node (lf 10805829783) (lf 1062977062656868364) (lf 10805829783) (lf 10805829783)) (lf 1513271053890756686) (lf 2023669) (lf 9372026949020989390894)) (node (node (lf 892973) (lf 8781641049076476379150) (lf 892973) (lf 892973)) (lf 9298167940976811278492) (lf 1153060609204256988) (lf 108863664209932)) (node (node (lf 134152768102578) (lf 9445525687243228184608) (lf 134152768102578) (lf 134152768102578)) (lf 1892455) (lf 3424567) (lf 1153009474127421472))) (node (node (node (lf 5436219407) (lf 4563697676) (lf 5436219407) (lf 5436219407)) (node (lf 1153027620231053472) (lf 129749620490308) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 110621361578709332567638062) (lf 9150539907251877609496)) (node (node (lf 87046201075363972919820312) (lf 1152999578522517518) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 1761367) (lf 16980582645) (lf 8265096213702441074752)) (node (node (lf 15839133869) (lf 5369004052) (lf 15839133869) (lf 15839133869)) (lf 9371954918370892693662) (lf 141304359002361) (lf 130849870561292)) (node (node (lf 1368215) (lf 8707863089876363362336) (lf 1368215) (lf 1368215)) (lf 1908841) (lf 3293511) (lf 135801497845808))) (node (node (node (lf 5838659603) (lf 1071953475719790604) (lf 5838659603) (lf 5838659603)) (node (lf 15570903238) (lf 1153042459476590672) (lf 15570903238) (lf 15570903238)) (lf 62129856913457) (lf 9298239962830412316700)) (node (node (lf 10773348923201055662114) (lf 990869989521391630) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 8120868889) (lf 113643749955258445950943288) (lf 1117018065336205412)) (node (node (lf 1071953480082833550) (lf 129749620391956) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 70925010313297) (lf 3260685) (lf 78073312083982)) (node (node (lf 516155) (lf 130849266237476) (lf 516155) (lf 516155)) (lf 136905372803273) (lf 3440987) (lf 127555362160720)))) (node (node (node (node (lf 548883) (lf 1044913185854963724) (lf 548883) (lf 548883)) (node (lf 11658900736126092673052) (lf 990888681219326000) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 68726792478821) (lf 3309933)) (node (node (lf 51129505521685) (lf 129749620490252) (lf 51129505521685) (lf 51129505521685)) (lf 7449731143) (lf 132507192074417) (lf 1080973873275338796)) (node (node (lf 1342104577880981538) (lf 1071934784022282254) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 2056411) (lf 8658067565) (lf 135799215603724)) (node (node (lf 1080969475564880040) (lf 1044923081459793952) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 59930430971973) (lf 3424553) (lf 135800423743520))) (node (node (node (lf 9961593105864873598982) (lf 87963346403340) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8657575969) (lf 8560280138883256778800) (lf 8657575969) (lf 8657575969)) (lf 8855504637150434525356) (lf 3187075)) (node (node (lf 88521357582479) (lf 1153051255569743884) (lf 88521357582479) (lf 88521357582479)) (lf 14698586323) (lf 2007219) (lf 8855301945472603127860)) (node (node (lf 59926672416805) (lf 87963346403348) (lf 59926672416805) (lf 59926672416805)) (lf 53332690034775) (lf 141304358887647) (lf 7986610188)) (node (node (lf 417831) (lf 1044923081460056096) (lf 417831) (lf 417831)) (lf 61029808365639) (lf 3350935) (lf 16576544804))) (node (node (node (lf 5436219425) (lf 122052099211276) (lf 5436219425) (lf 5436219425)) (node (lf 1459221260487139394) (lf 1071977664975962180) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 9372026984762366017742) (lf 6862999529118679597084)) (node (node (lf 123708011454623) (lf 7305631307199385174030) (lf 123708011454623) (lf 123708011454623)) (lf 1108007568553951430) (lf 16980549861) (lf 9298239982621621616704)) (node (node (lf 61026184060943) (lf 140746078584852) (lf 61026184060943) (lf 61026184060943)) (lf 53332690051153) (lf 9482770506747171700928) (lf 98415820308494)) (node (node (lf 4362543129) (lf 96761587040292) (lf 4362543129) (lf 4362543129)) (lf 66528037642343) (lf 3260747) (lf 7986610244))) (node (node (node (lf 117658348617879) (lf 120952453627916) (lf 117658348617879) (lf 117658348617879)) (node (lf 876635) (lf 1062977062656868432) (lf 876635) (lf 876635)) (lf 70926084186217) (lf 9372026940224896368670)) (node (node (lf 6912548903) (lf 1152999578522648590) (lf 6912548903) (lf 6912548903)) (lf 1549304248285167640) (lf 1153058410315284664) (lf 8412724220483030745172)) (node (node (lf 3288719401) (lf 990900775847247892) (lf 3288719401) (lf 3288719401)) (lf 6510223393) (lf 3211535) (lf 135799216144398)) (node (node (lf 8389140539) (lf 120952453726244) (lf 8389140539) (lf 8389140539)) (lf 9150666052579047833768) (lf 3277149) (lf 140749501890640)))) (node (node (node (node (lf 4765048839) (lf 87963077869580) (lf 4765048839) (lf 4765048839)) (node (lf 12953575599) (lf 1071953475719954480) (lf 12953575599) (lf 12953575599)) (lf 13429788193594314407980) (lf 3260783)) (node (node (lf 1946329101) (lf 1044956066809085964) (lf 1946329101) (lf 1946329101)) (lf 7449731087) (lf 141303419347121) (lf 8855446056262632734764)) (node (node (lf 1417261) (lf 8560181040999756775438) (lf 1417261) (lf 1417261)) (lf 12839492374438441861204) (lf 141304224768237) (lf 16576053260)) (node (node (lf 483379) (lf 792721499911225376) (lf 483379) (lf 483379)) (lf 64328208785445) (lf 3260715) (lf 135800424005664))) (node (node (node (lf 13825851535) (lf 87966299193356) (lf 13825851535) (lf 13825851535)) (node (lf 141300197744801) (lf 8560289146082511536176) (lf 141300197744801) (lf 141300197744801)) (lf 1957999) (lf 3309953)) (node (node (lf 122608365609119) (lf 792711602964168718) (lf 122608365609119) (lf 122608365609119)) (lf 6241820741) (lf 2056419) (lf 8265096207105371308084)) (node (node (lf 3020201997) (lf 87966299193364) (lf 3020201997) (lf 3020201997)) (lf 105784551419033653416149022) (lf 9445881521099734106334) (lf 122057803939852)) (node (node (lf 1564857) (lf 891800692518862880) (lf 1564857) (lf 1564857)) (lf 128108608643271) (lf 3227973) (lf 130849266098212))) (node (node (node (lf 10109185075051545919507) (lf 140746078584844) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12027736550504854511682) (lf 1071986461069115460) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9372026984762097385646) (lf 9297969746852769595420)) (node (node (lf 1008894837821505688) (lf 8560009904213916385294) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6510272597) (lf 991351) (lf 1026937276695609428)) (node (node (lf 97318524477583) (lf 990888681219162132) (lf 97318524477583) (lf 97318524477583)) (lf 8657838175) (lf 3162371) (lf 806232303759261710)) (node (node (lf 12416622745) (lf 1044931877552914468) (lf 12416622745) (lf 12416622745)) (lf 13282196226605860044900) (lf 3211601) (lf 129754385449028))) (node (node (node (lf 3825410069) (lf 130849266237452) (lf 3825410069) (lf 3825410069)) (node (lf 1925325) (lf 1153052355081388112) (lf 1925325) (lf 1925325)) (lf 70926084186161) (lf 1035937876733116456)) (node (node (lf 1384489) (lf 8117360104038119899150) (lf 1384489) (lf 1384489)) (lf 6376104027) (lf 8389615707) (lf 9371954912317672259668)) (node (node (lf 7583834161) (lf 127550328799252) (lf 7583834161) (lf 7583834161)) (lf 123710025212065) (lf 3391763) (lf 87964353036308)) (node (node (lf 3959791645) (lf 130849266335780) (lf 3959791645) (lf 3959791645)) (lf 893035) (lf 3277151) (lf 1062971569863491678)))) (node (node (node (node (lf 1646761) (lf 108856348934156) (lf 1646761) (lf 1646761)) (node (lf 12819325087) (lf 8191246178216592326704) (lf 12819325087) (lf 12819325087)) (lf 130307900350637) (lf 3441009)) (node (node (lf 14832378013) (lf 1044957166320730124) (lf 14832378013) (lf 14832378013)) (lf 16040845519) (lf 1153054011597586608) (lf 8855301942174068244526)) (node (node (lf 368677) (lf 1062927584633421838) (lf 368677) (lf 368677)) (lf 12839492374438441811996) (lf 141304224719069) (lf 98418102239244)) (node (node (lf 1532083) (lf 8191147090228696973344) (lf 1532083) (lf 1532083)) (lf 129757943210210) (lf 3440943) (lf 1044923081459916832))) (node (node (node (lf 3288457229) (lf 1062937480237678604) (lf 3288457229) (lf 3288457229)) (node (lf 141300197630113) (lf 1062958370958917700) (lf 141300197630113) (lf 141300197630113)) (lf 62129856897071) (lf 7822122132363240767512)) (node (node (lf 122606218043535) (lf 999877188910219278) (lf 122606218043535) (lf 122606218043535)) (lf 51132995510293) (lf 1859763) (lf 9298167918430513791028)) (node (node (lf 1441965) (lf 1062937480237678612) (lf 1441965) (lf 1441965)) (lf 9371954918371161194702) (lf 9408965512754617893054) (lf 135805256138764)) (node (node (lf 1564851) (lf 1062937480238071840) (lf 1564851) (lf 1564851)) (lf 131407143526599) (lf 3162439) (lf 96765009756208))) (node (node (node (lf 10182981059645284720658) (lf 990888681219162124) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 126457663258823) (lf 8781650087062056714310) (lf 126457663258823) (lf 126457663258823)) (lf 62129856946257) (lf 8855392004271011168284)) (node (node (lf 303139) (lf 792711602964299790) (lf 303139) (lf 303139)) (lf 6510272537) (lf 2023655) (lf 1008923977697722454)) (node (node (lf 131403519221903) (lf 1071953475719790612) (lf 131403519221903) (lf 131403519221903)) (lf 70925010329633) (lf 3424519) (lf 806241099852414990)) (node (node (lf 16711622825) (lf 5369266212) (lf 16711622825) (lf 16711622825)) (lf 132506789404873) (lf 3342673) (lf 120958292295760))) (node (node (node (lf 12483543196) (lf 999907975236206604) (lf 12483543196) (lf 12483543196)) (lf 128657491869900) (lf 62129454063665) (lf 9150368781461153497132)) (node (node (lf 10920940896786848227366) (lf 8781442890692871716878) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 8255168603) (lf 17114816731) (lf 8486511197877514797142)) (node (node (lf 132503030849709) (lf 1062970465587003412) (lf 132503030849709) (lf 132503030849709)) (lf 123709958095008) (lf 3277089) (lf 5369126932)) (node (node (lf 8389140533) (lf 1044957166320730148) (lf 8389140533) (lf 8389140533)) (lf 1007723) (lf 3424615) (lf 720654007852449804))))) (node (node (node (node (node (lf 286727) (lf 78070694395916) (lf 286727) (lf 286727)) (node (lf 11658630516849915559964) (lf 1153052355081388068) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 16846282987) (lf 3195245)) (node (node (lf 1286173) (lf 120952453726220) (lf 1286173) (lf 1286173)) (lf 7449747535) (lf 141303419363565) (lf 8855274919476792344620)) (node (node (lf 128105521225897) (lf 999877188910612494) (lf 128105521225897) (lf 128105521225897)) (lf 1810651) (lf 8389615709) (lf 135800423866400)) (node (node (lf 864788446912544936) (lf 87966299226144) (lf 864788446912544936) (lf 864788446912544936)) (lf 1876069) (lf 3326245) (lf 130849266098196))) (node (node (node (lf 1171471) (lf 129749619998732) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 1071953475720052784) (lf 1581121) (lf 1581121)) (lf 139104127393965) (lf 3252619)) (node (node (lf 10805829775) (lf 1071984262045827084) (lf 10805829775) (lf 10805829775)) (lf 1728595) (lf 2056437) (lf 8264979113515059462196)) (node (node (lf 7315234829) (lf 8781650056275731136526) (lf 7315234829) (lf 7315234829)) (lf 9298154428528259072156) (lf 2089087) (lf 135802974158860)) (node (node (lf 16376045746) (lf 891800691847757856) (lf 16376045746) (lf 16376045746)) (lf 61029942616163) (lf 3277117) (lf 16576446500))) (node (node (node (lf 3288604685) (lf 108856349065228) (lf 3288604685) (lf 3288604685)) (node (lf 1153027619828400288) (lf 130849266335812) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 110621361578709332299202606) (lf 8265105198911463276568)) (node (node (lf 123705863954589) (lf 720654008121032718) (lf 123705863954589) (lf 123705863954589)) (lf 6376054855) (lf 16712114405) (lf 8855446067257749012544)) (node (node (lf 1433647) (lf 122052099211284) (lf 1433647) (lf 1433647)) (lf 9371950412022486253726) (lf 141304359002305) (lf 135805658841100)) (node (node (lf 9076653869361316282518) (lf 8707908125872637149216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 62129454243941) (lf 3162443) (lf 990888681219186736))) (node (node (node (lf 10671562903) (lf 1153018270220419084) (lf 10671562903) (lf 10671562903)) (node (lf 647235) (lf 1044957166320730192) (lf 647235) (lf 647235)) (lf 70926084202577) (lf 8855446048566051340318)) (node (node (lf 10773348927599370608674) (lf 1044913185855143950) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 8120967193) (lf 141303956283625) (lf 1117019164847833190)) (node (node (lf 1071961176731410574) (lf 130849266237460) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 53332555735073) (lf 3293453) (lf 135799216046094)) (node (node (lf 16845889723) (lf 108857020432420) (lf 16845889723) (lf 16845889723)) (lf 9150666052579048063144) (lf 3178845) (lf 129754385449040)))) (node (node (node (node (lf 1161964990027153414) (lf 1062927584632881164) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 4362592287) (lf 999895880608284720) (lf 4362592287) (lf 4362592287)) (lf 68727060930661) (lf 3342701)) (node (node (lf 2214830093) (lf 130849266335756) (lf 2214830093) (lf 2214830093)) (lf 5302181903) (lf 141303419363505) (lf 1117002670294368300)) (node (node (lf 1342130966160048162) (lf 1152999578522910734) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1810525) (lf 8658067549) (lf 3422715916)) (node (node (lf 1080969475564863656) (lf 1062937480237711392) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 59930430971941) (lf 3162411) (lf 792721498770374688))) (node (node (node (lf 113811198828687) (lf 792721498568917004) (lf 113811198828687) (lf 113811198828687)) (node (lf 70922862469153) (lf 8707854091473201627184) (lf 70922862469153) (lf 70922862469153)) (lf 9298240007368015970476) (lf 3219847)) (node (node (lf 122606352326807) (lf 1153052355081388044) (lf 122606352326807) (lf 122606352326807)) (lf 14698602707) (lf 2056439) (lf 1008916279774150708)) (node (node (lf 3288702989) (lf 792721498568917012) (lf 3288702989) (lf 3288702989)) (lf 69825498701915) (lf 141304358756543) (lf 16576544780)) (node (node (lf 417815) (lf 1062937480237973536) (lf 417815) (lf 417815)) (lf 61029808136231) (lf 3547567) (lf 122052099334180))) (node (node (node (lf 1225005489071439884) (lf 127550328438796) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 178126521409602) (lf 1062971565098647620) (lf 178126521409602) (lf 178126521409602)) (lf 9372026984762366017710) (lf 900818891990007836)) (node (node (lf 123705863938201) (lf 720654011073822734) (lf 123705863938201) (lf 123705863938201)) (lf 1108007568553951382) (lf 16980549813) (lf 9372026958916594040896)) (node (node (lf 4228243471) (lf 96761587040276) (lf 4228243471) (lf 4228243471)) (lf 70925010329693) (lf 9482770506746634698944) (lf 78073311690766)) (node (node (lf 8120639529) (lf 96762392346660) (lf 8120639529) (lf 8120639529)) (lf 66527500754985) (lf 3293515) (lf 16576544836))) (node (node (node (lf 1253401) (lf 122052099473420) (lf 1253401) (lf 1253401)) (node (lf 1486246157188972610) (lf 1071984262045827152) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 62129722695761) (lf 7084324435803647606824)) (node (node (lf 15503532199) (lf 792711604306575374) (lf 15503532199) (lf 15503532199)) (lf 1549304248956272664) (lf 1121531563521933496) (lf 8855446078252865290324)) (node (node (lf 62125695688745) (lf 1153030364848504852) (lf 62125695688745) (lf 62125695688745)) (lf 8657838113) (lf 3375377) (lf 1044913185855266830)) (node (node (lf 3959857197) (lf 122052099571748) (lf 3959857197) (lf 3959857197)) (lf 9150666052578913616040) (lf 3293533) (lf 999920069864292403)))) (node (node (node (node (lf 9666409167489918418951) (lf 2416082956) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 12953575583) (lf 1153018270220582960) (lf 12953575583) (lf 12953575583)) (lf 13429788191944845590572) (lf 3285391)) (node (node (lf 51129237020685) (lf 1062970465587003404) (lf 51129237020685) (lf 51129237020685)) (lf 14966972615) (lf 141303419314353) (lf 8855464070661142249516)) (node (node (lf 3288703013) (lf 990869989521752078) (lf 3288703013) (lf 3288703013)) (lf 12839366271999406669852) (lf 141304224768221) (lf 98417028366348)) (node (node (lf 417827) (lf 7305703374689027883040) (lf 417827) (lf 417827)) (lf 107598678076773038304280644) (lf 3309867) (lf 87966299349024))) (node (node (node (lf 113261375897743) (lf 990879885126008844) (lf 113261375897743) (lf 113261375897743)) (node (lf 106115288670369) (lf 8781650074967428808752) (lf 106115288670369) (lf 106115288670369)) (lf 62129856929895) (lf 954862082686738484)) (node (node (lf 10671546511) (lf 78069889138702) (lf 10671546511) (lf 10671546511)) (lf 6241820693) (lf 2056403) (lf 8855392017465150701620)) (node (node (lf 7315234853) (lf 990879885126008852) (lf 7315234853) (lf 7315234853)) (lf 105785658228184424664121374) (lf 9445881521099734106302) (lf 135804584968204)) (node (node (lf 1515687) (lf 990879885126402080) (lf 1515687) (lf 1515687)) (lf 131407277777095) (lf 3260741) (lf 140746078707748))) (node (node (node (lf 29139004497941) (lf 96761587040268) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027664488512300269574) (lf 990900775847329862) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1974385) (lf 9297996768450533867548)) (node (node (lf 1008911880453079196) (lf 8707583856803861233678) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 8120885333) (lf 974951) (lf 1035944475950366804)) (node (node (lf 131403519221927) (lf 999895880608120852) (lf 131403519221927) (lf 131403519221927)) (lf 6510338081) (lf 3227907) (lf 78068748419086)) (node (node (lf 16711622837) (lf 1062946276330831908) (lf 16711622837) (lf 16711622837)) (lf 13282160193960349040680) (lf 3244369) (lf 135805524607044))) (node (node (node (lf 10805780631) (lf 140746078846988) (lf 10805780631) (lf 10805780631)) (node (lf 1794255) (lf 9445732885811436437596) (lf 1794255) (lf 1794255)) (lf 62129722499121) (lf 1117002670025932840)) (node (node (lf 57727112241189) (lf 8191147080333092323342) (lf 57727112241189) (lf 57727112241189)) (lf 6241869907) (lf 17114833147) (lf 8855464092651374805076)) (node (node (lf 91882494649641645491191848) (lf 129749620490260) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 141302345490593) (lf 3195157) (lf 98417028366356)) (node (node (lf 8389091373) (lf 140746078945316) (lf 8389091373) (lf 8389091373)) (lf 8255299691) (lf 3318163) (lf 1071984262045827123)))) (node (node (node (node (lf 13490266265) (lf 5368872972) (lf 13490266265) (lf 13490266265)) (node (lf 17114325179) (lf 990888681219424304) (lf 17114325179) (lf 17114325179)) (lf 139104127639725) (lf 3539313)) (node (node (lf 14765260957) (lf 1062971565098647564) (lf 14765260957) (lf 14765260957)) (lf 14966972559) (lf 1007667) (lf 8265096203806836424750)) (node (node (lf 3020201997) (lf 1071934784022380558) (lf 3020201997) (lf 3020201997)) (lf 9298167940976811344076) (lf 141304224653533) (lf 135801497583628)) (node (node (lf 3557072917) (lf 8560081971703559094304) (lf 3557072917) (lf 3557072917)) (lf 134155989721314) (lf 3309873) (lf 1044933530578911264))) (node (node (node (lf 5435940877) (lf 1071944679626637324) (lf 5435940877) (lf 5435940877)) (node (lf 869299194036617376) (lf 120952453726276) (lf 869299194036617376) (lf 869299194036617376)) (lf 69826438324327) (lf 7896017195049270280216)) (node (node (lf 8191210140627843072142) (lf 1044913185855012878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14765695186) (lf 1728691) (lf 8265006138411358617658)) (node (node (lf 15839133869) (lf 1071944679626637332) (lf 15839133869) (lf 15839133869)) (lf 8265145767599913156766) (lf 2105473) (lf 129754385448972)) (node (node (lf 1466535) (lf 1071944679627030560) (lf 1466535) (lf 1466535)) (lf 9076870068535266394278) (lf 3211591) (lf 135801497747504))) (node (node (node (lf 10182981059645553156114) (lf 999895880608120844) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 126458200129735) (lf 999920069864292432) (lf 126458200129735) (lf 126458200129735)) (lf 62129856946225) (lf 9150539909450900865052)) (node (node (lf 55528357437477) (lf 78069889269774) (lf 55528357437477) (lf 55528357437477)) (lf 8120885273) (lf 2023639) (lf 1080987069293920352)) (node (node (lf 131403384938639) (lf 1153018270220419092) (lf 131403384938639) (lf 131403384938639)) (lf 6510321745) (lf 3178765) (lf 1112485874513608718)) (node (node (lf 16711622809) (lf 120952453627940) (lf 16711622809) (lf 16711622809)) (lf 132506789388489) (lf 3211609) (lf 135804450734160))) (node (node (node (lf 14631026844) (lf 1044943972181000204) (lf 14631026844) (lf 14631026844)) (lf 15906611405) (lf 70926083956785) (lf 9371729710346070769708)) (node (node (lf 11879653543) (lf 9445525677347623534606) (lf 11879653543) (lf 11879653543)) (lf 12765696389844770185298) (lf 17114816699) (lf 8855446079352376918102)) (node (node (lf 106114751783081) (lf 1071977664975962132) (lf 106114751783081) (lf 106114751783081)) (lf 1153045214564941984) (lf 3178789) (lf 12013142036)) (node (node (lf 3557138461) (lf 1071978764487606308) (lf 3557138461) (lf 3557138461)) (lf 16040960235) (lf 3211625) (lf 78067741605900))))) (node (node (node (node (node (lf 548871) (lf 990869989521211404) (lf 548871) (lf 548871)) (node (lf 11658900736126495391788) (lf 891809487940780080) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 1941613) (lf 3244397)) (node (node (lf 18143888187405) (lf 122052099571724) (lf 18143888187405) (lf 18143888187405)) (lf 5436465167) (lf 132507192107185) (lf 1026930677746794540)) (node (node (lf 15637815465) (lf 1044913185855406094) (lf 15637815465) (lf 15637815465)) (lf 1827035) (lf 70926889558125) (lf 16576544819)) (node (node (lf 1080961229026328744) (lf 990879885126041632) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 59930162520101) (lf 3375401) (lf 87964353069088))) (node (node (node (lf 3154370575) (lf 130849265844236) (lf 3154370575) (lf 3154370575)) (node (lf 4362477601) (lf 1153018270220681264) (lf 4362477601) (lf 4362477601)) (lf 9298240007368016167116) (lf 3408249)) (node (node (lf 12819112095) (lf 1153049056546455564) (lf 12819112095) (lf 12819112095)) (lf 5839151123) (lf 2007267) (lf 9297996781644673400884)) (node (node (lf 3288703013) (lf 8707908115977032499214) (lf 3288703013) (lf 3288703013)) (lf 9298167940976408625308) (lf 70927023726687) (lf 5369126924)) (node (node (lf 466995) (lf 87966299488288) (lf 466995) (lf 466995)) (lf 61029942616135) (lf 3309885) (lf 5369126948))) (node (node (node (lf 5436088333) (lf 5369004044) (lf 5436088333) (lf 5436088333)) (node (lf 565315) (lf 140746078945348) (lf 565315) (lf 565315)) (lf 110621361574202983892762670) (lf 9150548914451132366872)) (node (node (lf 106113677910169) (lf 6493974567954688507918) (lf 106113677910169) (lf 106113677910169)) (lf 122609976631495) (lf 16712114389) (lf 9298167925027583557696)) (node (node (lf 3288719375) (lf 127550328438804) (lf 3288719375) (lf 3288719375)) (lf 1843297) (lf 141304224751809) (lf 140754065293324)) (node (node (lf 1515577) (lf 8781695102167609573408) (lf 1515577) (lf 1515577)) (lf 66527500755045) (lf 3195211) (lf 5369266227))) (node (node (node (lf 14429659287) (lf 108856349327372) (lf 14429659287) (lf 14429659287)) (node (lf 745551) (lf 1071978764487606352) (lf 745551) (lf 745551)) (lf 70926084202545) (lf 9371954882630858309662)) (node (node (lf 10773348927599370633253) (lf 1062927584633061390) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 1549304248956272724) (lf 141303956185273) (lf 8265105231896812109908)) (node (node (lf 1071961176664227982) (lf 140746078846996) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 70925010313249) (lf 3326221) (lf 78070694699022)) (node (node (lf 137451705688242) (lf 990900775847247908) (lf 137451705688242) (lf 137451705688242)) (lf 8855486620552901755048) (lf 3195229) (lf 130849266335795)))) (node (node (node (node (lf 4764852231) (lf 1071934784021839884) (lf 4764852231) (lf 4764852231)) (node (lf 4228341807) (lf 1044931877553078320) (lf 4228341807) (lf 4228341807)) (lf 13429788193594314408036) (lf 3162479)) (node (node (lf 51129505521677) (lf 140746078945292) (lf 51129505521677) (lf 51129505521677)) (lf 7449862223) (lf 141303419347177) (lf 8855392013067104190508)) (node (node (lf 1342130966965354530) (lf 891790796914212878) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 53332555817045) (lf 8389566557) (lf 12012650508)) (node (node (lf 1466419) (lf 1071944679626670112) (lf 1466419) (lf 1466419)) (lf 57731139018789) (lf 3195179) (lf 806241101060374560))) (node (node (node (lf 11678236815) (lf 87965493886988) (lf 11678236815) (lf 11678236815)) (node (lf 106115691323553) (lf 8781641067768174051376) (lf 106115691323553) (lf 106115691323553)) (lf 9298226494919463764140) (lf 3416479)) (node (node (lf 105014166282383) (lf 720654007852498958) (lf 105014166282383) (lf 105014166282383)) (lf 119861130461395) (lf 2023651) (lf 1026930678283665460)) (node (node (lf 7315267629) (lf 87965493886996) (lf 7315267629) (lf 7315267629)) (lf 69825364451415) (lf 140204578824415) (lf 120952453488652)) (node (node (lf 93696104730989123072213014) (lf 1071944679626932256) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 108203214782563847118798886) (lf 3178821) (lf 127555362160676))) (node (node (node (lf 1225023082331373580) (lf 129749620129804) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 178127595151426) (lf 1071978764487606340) (lf 178127595151426) (lf 178127595151426)) (lf 8855513644349823500462) (lf 7822230220953321111580)) (node (node (lf 123708011454621) (lf 8117288046444081840142) (lf 123708011454621) (lf 123708011454621)) (lf 1108003719927611542) (lf 16443547829) (lf 963886881912307796)) (node (node (lf 7449468943) (lf 891809487940616212) (lf 7449468943) (lf 7449468943)) (lf 53332690051105) (lf 9482770504547611443392) (lf 135799215652878)) (node (node (lf 12953526453) (lf 990888681219162148) (lf 12953526453) (lf 12953526453)) (lf 62129454227497) (lf 3342667) (lf 135804450734148))) (node (node (node (lf 1677910037) (lf 127550328700940) (lf 1677910037) (lf 1677910037)) (node (lf 1695949) (lf 1153049056546455632) (lf 1695949) (lf 1695949)) (lf 62129722695729) (lf 8264916056523206393896)) (node (node (lf 15503581351) (lf 7305703364793423233038) (lf 15503581351) (lf 15503581351)) (lf 1549304248956256280) (lf 1153058410315186360) (lf 9150593983432754987092)) (node (node (lf 7583703085) (lf 120952453726228) (lf 7583703085) (lf 7583703085)) (lf 70925010214945) (lf 3440913) (lf 1071934784022142990)) (node (node (lf 3959857181) (lf 127550328799268) (lf 3959857181) (lf 3959857181)) (lf 1925227) (lf 3162463) (lf 1071977664975962163)))) (node (node (node (node (lf 1384601) (lf 96760244633612) (lf 1384601) (lf 1384601)) (node (lf 17114341567) (lf 891809488611885104) (lf 17114341567) (lf 17114341567)) (lf 13429788193594314358828) (lf 3309935)) (node (node (lf 6241361941) (lf 1071977664975962124) (lf 6241361941) (lf 6241361941)) (lf 16040714439) (lf 1153054011731837160) (lf 9298185928430976794668)) (node (node (lf 3288702989) (lf 999877188910710798) (lf 3288702989) (lf 3288702989)) (lf 12839492374438441861148) (lf 139105067180253) (lf 135800423710732)) (node (node (lf 417811) (lf 792721500716531744) (lf 417811) (lf 417811)) (lf 130307766132963) (lf 3326251) (lf 98417028759584))) (node (node (node (lf 113261375897743) (lf 999887084514967564) (lf 113261375897743) (lf 113261375897743)) (node (lf 141300197695665) (lf 9445732861622180626480) (lf 141300197695665) (lf 141300197695665)) (lf 69826572574827) (lf 1080980466318344259)) (node (node (lf 12819095695) (lf 78070694445070) (lf 12819095695) (lf 12819095695)) (lf 5704818709) (lf 2056371) (lf 8855401024664405458996)) (node (node (lf 59926403915789) (lf 999887084514967572) (lf 59926403915789) (lf 59926403915789)) (lf 105785658228184424395685918) (lf 9445881521099733975230) (lf 127550328561676)) (node (node (lf 1515671) (lf 999887084515360800) (lf 1515671) (lf 1515671)) (lf 131407277777063) (lf 3293509) (lf 96761587064880))) (node (node (node (lf 10182836931263069331474) (lf 891809487940616204) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12027736546106338197510) (lf 999907975236288582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856946281) (lf 7822284264148849655836)) (node (node (lf 1008911880453079192) (lf 8781370833098833657870) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 5839167513) (lf 2040055) (lf 1080980472224153684)) (node (node (lf 105015240155279) (lf 1044931877552914452) (lf 105015240155279) (lf 105015240155279)) (lf 70925010329681) (lf 3318163) (lf 98415820439566)) (node (node (lf 12953526425) (lf 1071953475719790628) (lf 12953526425) (lf 12953526425)) (lf 13282196226605860028456) (lf 3260753) (lf 1062958375723958342))) (node (node (node (lf 12416458905) (lf 108857020432396) (lf 12416458905) (lf 12416458905)) (lf 1925327) (lf 70926084153425) (lf 8265096200508301541416)) (node (node (lf 57727649128485) (lf 8560081961807954444302) (lf 57727649128485) (lf 57727649128485)) (lf 8255152219) (lf 16980598971) (lf 9298239993616737894484)) (node (node (lf 97318524526761) (lf 130849266335764) (lf 97318524526761) (lf 97318524526761)) (lf 141302345474209) (lf 3227925) (lf 96760446189588)) (node (node (lf 8389091357) (lf 1044956066809085988) (lf 8389091357) (lf 8389091357)) (lf 909419) (lf 3391845) (lf 1153049056546455603)))) (node (node (node (node (lf 13423149208) (lf 120952453234700) (lf 13423149208) (lf 13423149208)) (node (lf 12819226783) (lf 999895880608383024) (lf 12819226783) (lf 12819226783)) (lf 132507057823917) (lf 3359091)) (node (node (lf 1302559) (lf 1071978764487606284) (lf 1302559) (lf 1302559)) (lf 16040714383) (lf 679987) (lf 8855392014166615818286)) (node (node (lf 7315234853) (lf 1152999578523009038) (lf 7315234853) (lf 7315234853)) (lf 8265136760400524181660) (lf 139104664527069) (lf 12013043724)) (node (node (lf 7852171301) (lf 8707655924293503942688) (lf 7852171301) (lf 7852171301)) (lf 134156258156770) (lf 3359031) (lf 1112516662047604768))) (node (node (node (lf 3288604687) (lf 1153009474127265804) (lf 3288604687) (lf 3288604687)) (node (lf 1153027620231119024) (lf 122052099571780) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 110621361578709332567834702) (lf 7896161310237346398232)) (node (node (lf 1318945) (lf 1062927584632930318) (lf 1318945) (lf 1318945)) (lf 16376307922) (lf 9224480056518695862450) (lf 8855301948771138011194)) (node (node (lf 15839133869) (lf 96760244764692) (lf 15839133869) (lf 15839133869)) (lf 9371954918371161194654) (lf 70927023841401) (lf 135805524606988)) (node (node (lf 1564839) (lf 1153009474127659040) (lf 1564839) (lf 1564839)) (lf 9076870068535266164902) (lf 3227975) (lf 96762392371248))) (node (node (node (lf 10182981059645553180693) (lf 1044931877552914444) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 126458200178887) (lf 1044956066809086032) (lf 126458200178887) (lf 126458200178887)) (lf 70926084202601) (lf 8265105201110486532124)) (node (node (lf 55528894308389) (lf 891790796242845710) (lf 55528894308389) (lf 55528894308389)) (lf 8120967253) (lf 2039929) (lf 1035953272043389028)) (node (node (lf 131404458745999) (lf 5369266196) (lf 131404458745999) (lf 131404458745999)) (lf 8657838173) (lf 3195149) (lf 78069889392654)) (node (node (lf 9150449853405299277976) (lf 127550328700964) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 136904835899593) (lf 3227993) (lf 122052099571763))) (node (node (node (lf 119859250970780) (lf 1062958370958917644) (lf 119859250970780) (lf 119859250970780)) (lf 15839494349) (lf 111225898279995991999184944) (lf 6862999537914772619308)) (node (node (lf 128104984289447) (lf 891790796243107854) (lf 128104984289447) (lf 128104984289447)) (lf 14967087323) (lf 16846250171) (lf 9150593984532266614870)) (node (node (lf 132503030849705) (lf 1062977062656868372) (lf 132503030849705) (lf 132503030849705)) (lf 140752589668512) (lf 3195173) (lf 16576544788)) (node (node (lf 8389042221) (lf 1153043558988234788) (lf 8389042221) (lf 8389042221)) (lf 15906726115) (lf 3228009) (lf 792711602964119564))))) (node (node (node (node (node (lf 286739) (lf 999877188910170124) (lf 286739) (lf 286739)) (node (lf 11658900732827557789724) (lf 96762392510512) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 68727060930667) (lf 3260781)) (node (node (lf 2214830101) (lf 127550328799244) (lf 2214830101) (lf 2214830101)) (lf 6375989319) (lf 141303419363561) (lf 1035937877001551916)) (node (node (lf 15637881001) (lf 1062927584633323534) (lf 15637881001) (lf 15637881001)) (lf 1794259) (lf 70926889492573) (lf 98415820259340)) (node (node (lf 1080969475564880044) (lf 999887084515000352) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 55531981545509) (lf 3408169) (lf 98417028399136))) (node (node (node (lf 5301985295) (lf 140746078453772) (lf 5301985295) (lf 5301985295)) (node (lf 8657575985) (lf 8191345257408394657840) (lf 8657575985) (lf 8657575985)) (lf 9298240007368016167084) (lf 3449251)) (node (node (lf 14966595743) (lf 1071986461069115404) (lf 14966595743) (lf 14966595743)) (lf 14430150867) (lf 2007251) (lf 8265006135112823734324)) (node (node (lf 26941055082509) (lf 8781695092272004923406) (lf 26941055082509) (lf 26941055082509)) (lf 1826911) (lf 141304358985951) (lf 12013142028)) (node (node (lf 516147) (lf 999887084515262496) (lf 516147) (lf 516147)) (lf 61029942616103) (lf 3326269) (lf 12013142052))) (node (node (node (lf 5436219405) (lf 120952453365772) (lf 5436219405) (lf 5436219405)) (node (lf 581699) (lf 1062970465587003460) (lf 581699) (lf 581699)) (lf 132507192090799) (lf 9150593950447406153752)) (node (node (lf 123705863954585) (lf 720654010268516366) (lf 123705863954585) (lf 123705863954585)) (lf 122609976533143) (lf 16712114357) (lf 9371954901322555981888)) (node (node (lf 7449485359) (lf 130849265975316) (lf 7449485359) (lf 7449485359)) (lf 6510338141) (lf 9482770506747171700960) (lf 78068748288014)) (node (node (lf 3825639465) (lf 8781713116566119088160) (lf 3825639465) (lf 3825639465)) (lf 57731273498665) (lf 3244363) (lf 12013142084))) (node (node (node (lf 14429708439) (lf 5369266188) (lf 14429708439) (lf 14429708439)) (node (lf 876623) (lf 1153043558988234832) (lf 876623) (lf 876623)) (lf 62129856716849) (lf 9298239963929923944478)) (node (node (lf 3154452519) (lf 1071934784022020110) (lf 3154452519) (lf 3154452519)) (lf 1549291054145634328) (lf 9445854497302812360888) (lf 9150548947436481200212)) (node (node (lf 1450033) (lf 108857020432404) (lf 1450033) (lf 1450033)) (lf 8657838161) (lf 3162383) (lf 98415820800014)) (node (node (lf 4362559541) (lf 1044943972181000228) (lf 4362559541) (lf 4362559541)) (lf 9150634525732254580904) (lf 3244381) (lf 130853897093200)))) (node (node (node (node (lf 4764917767) (lf 1152999578522468364) (lf 4764917767) (lf 4764917767)) (node (lf 12953575611) (lf 1062946276330995760) (lf 12953575611) (lf 12953575611)) (lf 13429734148749317144620) (lf 3211631)) (node (node (lf 6241394717) (lf 999920069864292364) (lf 6241394717) (lf 6241394717)) (lf 6375989263) (lf 132507057856689) (lf 9298113870836938735660)) (node (node (lf 1342130966965370914) (lf 8117459183229922230286) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 68725718605853) (lf 8389501021) (lf 7986118668)) (node (node (lf 434227) (lf 1153009474127298592) (lf 434227) (lf 434227)) (lf 59930162274341) (lf 3244331) (lf 98417028661280))) (node (node (node (lf 13825720463) (lf 891800691847462924) (lf 13825720463) (lf 13825720463)) (node (lf 141300197744817) (lf 9445723854422925869104) (lf 141300197744817) (lf 141300197744817)) (lf 9298240007367613317292) (lf 3383707)) (node (node (lf 122606352326799) (lf 78067741655054) (lf 122606352326799) (lf 122606352326799)) (lf 1744981) (lf 2023603) (lf 1080973873812209716)) (node (node (lf 59926672416781) (lf 891800691847462932) (lf 59926672416781) (lf 59926672416781)) (lf 105785658228184424664186958) (lf 140203773386943) (lf 120958292295692)) (node (node (lf 1515699) (lf 1153009474127560736) (lf 1515699) (lf 1515699)) (lf 131407277777123) (lf 3195205) (lf 135805256138788))) (node (node (node (lf 5570207763) (lf 130849265975308) (lf 5570207763) (lf 5570207763)) (node (lf 1630279) (lf 1153043558988234820) (lf 1630279) (lf 1630279)) (lf 9372026984762365821102) (lf 7896017197248293535772)) (node (node (lf 864779649745649816) (lf 8191075022739054264334) (lf 864779649745649816) (lf 864779649745649816)) (lf 1108007568553853078) (lf 16443416757) (lf 1008922878186094676)) (node (node (lf 91277957943850287122137102) (lf 96762392346644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510338129) (lf 9482761497348356702400) (lf 720654009127665678)) (node (node (lf 12416622761) (lf 999895880608120868) (lf 12416622761) (lf 12416622761)) (lf 66527500738601) (lf 3178833) (lf 135804584968260))) (node (node (node (lf 2214797333) (lf 129749620391948) (lf 2214797333) (lf 2214797333)) (node (lf 1794253) (lf 1071986461069115472) (lf 1794253) (lf 1794253)) (lf 70926084186193) (lf 1026930677478359080)) (node (node (lf 126455515512999) (lf 792711605111881742) (lf 126455515512999) (lf 126455515512999)) (lf 1794139) (lf 2056315) (lf 9298167936022699835476)) (node (node (lf 7583703081) (lf 122052099571732) (lf 7583703081) (lf 7583703081)) (lf 141302345490653) (lf 3522833) (lf 1152999578522771470)) (node (node (lf 8389091381) (lf 129749620490276) (lf 8389091381) (lf 8389091381)) (lf 7449976939) (lf 3211615) (lf 1044957166320730163)))) (node (node (node (node (lf 1646745) (lf 4563566604) (lf 1646745) (lf 1646745)) (node (lf 12819325103) (lf 8117459201921619902512) (lf 12819325103) (lf 12819325103)) (lf 139104396091627) (lf 3342703)) (node (node (lf 6241361933) (lf 1153042459476590604) (lf 6241361933) (lf 6241361933)) (lf 13893165199) (lf 1153054011731804336) (lf 9372026947921477763116)) (node (node (lf 7315267629) (lf 1044913185855504398) (lf 7315267629) (lf 7315267629)) (lf 12839492372788973043740) (lf 141304224719085) (lf 16576184332)) (node (node (lf 1482931) (lf 8117360113933724549152) (lf 1482931) (lf 1482931)) (lf 134706081112293) (lf 3359023) (lf 990879885126164512))) (node (node (node (lf 2214715405) (lf 1044923081459761164) (lf 2214715405) (lf 2214715405)) (node (lf 141300197695649) (lf 108857020432452) (lf 141300197695649) (lf 141300197695649)) (lf 69826572574823) (lf 1144046255204073539)) (node (node (lf 14966579343) (lf 990869989521260558) (lf 14966579343) (lf 14966579343)) (lf 7852433429) (lf 1859795) (lf 8412724202890844700724)) (node (node (lf 7315234829) (lf 1044923081459761172) (lf 7315234829) (lf 7315234829)) (lf 122610245099679) (lf 9445881518900173848766) (lf 127555362160652)) (node (node (lf 2023609) (lf 1044923081460154400) (lf 2023609) (lf 2023609)) (lf 128108608413863) (lf 3342661) (lf 98418102403120))) (node (node (node (lf 10182981046451145187346) (lf 96762392346636) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 117661570236615) (lf 1071965570347958342) (lf 117661570236615) (lf 117661570236615)) (lf 70926084202605) (lf 1080973872201596956)) (node (node (lf 1008911880453062808) (lf 9445453619753585475598) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 8120967255) (lf 2089207) (lf 1117009269243183188)) (node (node (lf 131404458762415) (lf 1062946276330831892) (lf 131404458762415) (lf 131404458762415)) (lf 53332689952801) (lf 3383707) (lf 792711603165724686)) (node (node (lf 16711688377) (lf 108856349327396) (lf 16711688377) (lf 16711688377)) (lf 128108608659657) (lf 3293521) (lf 120952453726259))) (node (node (node (lf 101165808427158) (lf 990900775847247884) (lf 101165808427158) (lf 101165808427158)) (lf 1925339) (lf 70926084153393) (lf 8265105207707556298792)) (node (node (lf 57728185999397) (lf 8707655914397899292686) (lf 57728185999397) (lf 57728185999397)) (lf 6376087635) (lf 17114816747) (lf 8412724221582542372950)) (node (node (lf 106114751783085) (lf 140746078945300) (lf 106114751783085) (lf 106114751783085)) (lf 140752589668572) (lf 3277077) (lf 16576446484)) (node (node (lf 4362510381) (lf 1071977664975962148) (lf 4362510381) (lf 4362510381)) (lf 876643) (lf 3408231) (lf 78066667864076)))) (node (node (node (node (lf 3020136461) (lf 122052099080204) (lf 3020136461) (lf 3020136461)) (node (lf 17114325167) (lf 1044931877553176624) (lf 17114325167) (lf 17114325167)) (lf 139104127590573) (lf 3391859)) (node (node (lf 52229017165839) (lf 1153043558988234764) (lf 52229017165839) (lf 52229017165839)) (lf 7584096337) (lf 111830139851395718072385586) (lf 9298239972726016966702)) (node (node (lf 368653) (lf 8191345238716696985614) (lf 368653) (lf 368653)) (lf 9298167940976811344028) (lf 1153060609606910172) (lf 16576446476)) (node (node (lf 12349513906) (lf 8781442900588476366880) (lf 12349513906) (lf 12349513906)) (lf 134156258181349) (lf 3408183) (lf 1071944679626792992))) (node (node (node (lf 5436088335) (lf 96760244764684) (lf 5436088335) (lf 5436088335)) (node (lf 1153027620231119008) (lf 127550328799300) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 110620845065368920025317422) (lf 8265096191712208519192)) (node (node (lf 4362346527) (lf 1071934784021889038) (lf 4362346527) (lf 4362346527)) (lf 16376365269) (lf 8121131109) (lf 9298167921729048674362)) (node (node (lf 1933485) (lf 4563697684) (lf 1933485) (lf 1933485)) (lf 9371954918371161129118) (lf 116061638510494949099438144) (lf 130849266098188)) (node (node (lf 1564823) (lf 8781641058972081029152) (lf 1564823) (lf 1564823)) (lf 9076870067985174806694) (lf 3260743) (lf 98418102501424))) (node (node (node (lf 2080579607) (lf 1062946276330831884) (lf 2080579607) (lf 2080579607)) (node (lf 15638012103) (lf 1071977664975962192) (lf 15638012103) (lf 15638012103)) (lf 62129856913489) (lf 9371909845535072895004)) (node (node (lf 10773132750418941878306) (lf 78070694576142) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 6510256153) (lf 8658034793) (lf 1080989268317175908)) (node (node (lf 1071961176731410598) (lf 120952453627924) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6510321697) (lf 3244301) (lf 98415820701710)) (node (node (lf 1531963) (lf 129749620391972) (lf 1531963) (lf 1531963)) (lf 136904835899561) (lf 3277145) (lf 127550328799283))) (node (node (node (lf 14631256220) (lf 1071965570347876364) (lf 14631256220) (lf 14631256220)) (lf 5436465223) (lf 111225344864161882050265136) (lf 900818893063749676)) (node (node (lf 15637749927) (lf 78070694838286) (lf 15637749927) (lf 15637749927)) (lf 14832853203) (lf 16846119099) (lf 9298240000213807661152)) (node (node (lf 132504104607919) (lf 792721498568949792) (lf 132504104607919) (lf 132504104607919)) (lf 6913040483) (lf 3227941) (lf 120952453488660)) (node (node (lf 8389042205) (lf 1071984262045827108) (lf 8389042205) (lf 8389042205)) (lf 16846266603) (lf 3309929) (lf 78069889089548))))))
set_option maxRecDepth 524288 in
private def p20826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2588c51709792c3e13d851b08492c361c6824c96170ae41254b09843613ec29c461d872e1872583c26d04ea10a2582c2a705952c0e1fd848508512c061788312950301d45404abb85e22aea57ec38d15f92bfe2dc85ac95fb09341d285ad0b72095219cc52906712b1e052807f03ca17b425984a3057a0c8a2b4c0290ad2042a55ec0d902152aee1a38312951f0a645474ab78aa6180253ac2f10b9b042c2ca85cc94b309dc2244a55827e062a318c23901a918be08281888c5b0534085462b8562092a314c23909160622313c0930041138618284e08c470ae412446218a52152a30fc3a504a9170612a843f0c2a1702309c159006118360ac829d006517f614b80348beb0fbc0a4844087670ecc12c45f381f604040e1452f852e00ba0ecc27b03b10f4e12283d289c30a6455b42e3853214ba074c4d301d10586089816085bb0b8c16e424b848a092a124c24504910936122824c89a313442704251848e094212ac24704a9094e12382528bdb066456345ab94aa09fc52c45a985322af22b7c5ab0add127e313849e8027189c00945a78b52169a2cac5a90b29160e2d485828ae318ac2b8457d8c5615f22f0c62d0c3d014631680508bbf18b42fa45978c5e165a2eec5f30c6116962f985a48b97184c2ef400b8c46002a2e4c6230bf9171e31185dc8b7b188c2de45538c52154a2a8c6290aa11716314860c8b8718a42f6449f8c42127a17dc5e105f509ae2e4826a8b3f171c13545718b8a09aa2acc5cb04d5154e2e1826a835b167c0d640518ae20142009c5590025002e2a9800a8aa31544005463d89aa18f2075c4d901d514c626b85308a73135c29c453389ae14ca273c4d509cd14de26b85368987136453a43bf89b20efa1ddc4d907750ef626c83bc80cb136c03242c989b60b22165c4db05950b3e26d82ce82b70a740ad44af895e2aea1efc3df0985184622083330c2217c630985f095cb0a5413c4ae186022b922bbc57715c2008232fc5250cbd2bd608080fb075a2bd40674afb858609ac12985c50c5616ea18ec26d04e60c7257cc151038518562f9861495ef14942204af5875a05ec0164af3845a055c0c44af187de1102577c3a507a12bb61268aeb8b62103a574c1050039056e0ad803095cf02cc0e14ae585fe12f252aca55050e0a245324ae3820e070a570c6130ac10e061f583e907020efa56fc4e30a9d2b7618280b700f51576315855c84c7099413182b9062e092c2f4c5e90c2616ca558c50f0821162e558858a8c0f099c132850f0c0d13b626a84ec8bf302040f2c19903c90b3626d82cc847b189c2fc40d181a603440ea823c8c0f181c208461f8c3e127a56dc0b7005d2b66021888a95af200c02188ca95ab0d7c1894ad386262b462f285d08c07180c31585d08ae718ac2b9423b837e08ea2bac6230ae92ac631485ac88070bf455844018806100425e4acf81320c82566c0a3005d2b2e11881c309ca153a52aca5914ae0a3452a4a5985060a0452c4ac990ea00e44864ab786e62ada297c52f067d2b1e27a81e4958b0d4c0604ac386960c52560caa30c01168e30985a28acb16a42b245798c2615e22f2c62b0bc9181e3038a9906292afe17e833e957b0bf4294836f067d2aee0dd84b907750f4e1e9824c9573122c2274ab78a520cfa118c231046e070a53fca7f082129ce1ad888e8b3717cc2cd4a67956e299c1a7835b14e5299e55b8a61068e299a55bc35106ce0d7452d43ad815202b40e140e981d20eb2304c02114fe103a1a0c5f30c110cf61a0827306792ad613a8277067514d626b821b0a692ace1c68a9295630dc419045cd8b9a09aa557c5af0ba117662b285a90bb113a626a84e8955b18ac3014a8b89aa2a2a555c7fd008a23ba554c037007e215a553c0cd048116be31585ae954b191443146478aca16a42db464580762892321c8b1129e00ec40a4641918e18fe01d89a48c3b0e5425e459d823627ba279c4d709e614c20d1c1970345155e2ab861d093d14d627d85348b13155c2ce81ac896b189c2c441bd896a070a0d0c4d7043e14d429b84b502a6070a0b1c1970341058608d811d10bd01660b081bd02c500160028001056a066c12580590bff16cc2edc6130aed1486181807a8a3f01fc0cc81e50956070a0cfc197033d13ae29084a30a3d130e26a84c30c790e7e26a863e87330e64252839e84870ac415a88b68483090c0d8824083b3146c2a7831b03b21314275422f846a08bc0e143d38b6a0f4c2aac5550bfd16c630285a18c4616c22ccc1bd0479129e2d7862b0bb50afe0a781ad0b32189c2d042bb8576129c15f40eb81d60ef231ec1d909d50b4631e86410c8a0b4432344ed83b613b231fc1db09d518f616e864305a618fa16ec2d705ba18f2551c6290b152a86122855b0b5a092c157802101060c8a54fc389081d2a7618a8a9b8ac22a6630985e8952f09141c7824c8b2715542c94a9587f609e2549c245049a038c548c5b50b0317cc2c0458d8c5616322b4c5690b192a3e1828278951b0fd40a3810a951713042744a8981ea0e3407045b98c5216e2543c45b081d2a161f8840e9507162c314855a8acf18a42b34a8180e6070a2b4c62b0ad129fe30485f30ac529f62af857f8c4615fa53dc38b081d29e614c845094ef136407581c294eb03b41df406580ca0b2a07ec10301fa070a1d6c37f0759) (ReplayFast.packedGroup 6 0x15162a281d71515294610f8536947329f407144c7842608fa0e9c1d3098e058a492c5a30ac11f4e08d8ab28fa3047c01046fd81b22a4a37cc3f112891bde2d0859e898b13141cf46778a5602c419f41c18382057a30fc0a31629161e095886e8803036454643e188022dc2198c09d05820cc20e8c1d1033d05fe520817f141e0f6e023886e806b175c01a861504d210f20bfc17f10dd0f66006861e87570d6c15043a986d20a820bfca4102fe00ec483439382a62a020bfca4102fe01144d5417f9482114c3e887d307260d145968a4b05020a842e8855d014600b40bf815502a22a0406789df01062cca1c9ca41165a292c1a789250726028c06a817f00590e4e3098a51165a292c5d481670fa21f4c039807515f20a5c51c8261059e0b0c1e083db07c20f6437b86fd0cee1be425f81cb07560ea407c8587072524965208ba90fa21f4c4928bab135621bc01d8907003a01d45968baf00e6292c57c829714720b3c5be4baf965a0d3c525492594822ea45d7801d0fa21f4c43780451356031c4924bb18c2a110230bc43f0b2b165430b4ba9975229025d6c59316392ea65d689ab02fa1f443e98ba9175f241c01d886e975b29045d5c04510dd2ea608080fb075a00b25d3c0a100f5073e0e7819e8c2300bc018809d0286184201ac2970bae173c30a85c306660cbc04e82c1006a09740a183a10885030e061852e974b0a0c1408a4c8bbf09bc2ef4ba38a1e0fbc4a24b6b85062c2c5578b6a9743180c207433b85820cea5cfc267026a103a2f4c24b0bd20c42108c21102bd2e7603382ca9737028c2974b99860a0b1415640af815e14ba5cbc5e7172b16841244b5d85fa0dbc5ae420d841a04325a8c1d5047d036e06d80dd04112496016815102aa2a0210cc21903c910be145842e91cb249446d88e307122392492cb51071a0e3c4924b51920e0e2c48242cd859a2d441654b9385960b4257acaf510a92b7e28c8ade8ed31da438480410e551da601c80470ed11d665c5875892fb0ad44be40e581ea066c0724b91871209325c7c0410ff52e3632380208eb31efc3ac803b0e312e2e5c58039008e1d9a5c5c72700821c1a5c4c86700821ffa5c3c24d15232a440724b858b022e0e2b1802097030e545704b7f900e010442d4b7d85861b625b9c7f70082206a594c8f710be202c020888891ef2ca4510803b11ed2ca6023891980722462376c84b071e2282373c04110b91b96006828b00510b8601c88fe85bb0a041a782a085ab136426b844885a30b4416e82e105b20b5437642e18dce0b7c37e42dd85c20b7416d86e495eb0b0c42d4ac787de0a0c2a94ab98a522ae253fc09d05820cd219dc09d067527e62e885af161527d617882810ae10c960068254863f0c7c137832493cf2a6418c41a183422dcc4c449d18aca185a0d0c1a113d9251653f80208f5f026429047ad858610be006825284d70c14053833a83432df4425804713a200ec471842f13fe0fd459689f9034227d41788283128a2b1c135865f95322dea0d0c84b008e274401d88e30f5e1eb404c81a115ea007432ec0a31651068604c884b0076238c59689f9008e274421789ff158e1ebc3d6807300ea2be41a7829713ce0b3c161865d018e0dd40168a010342197a5bec24513b92dee1598aba96f3156c0104b77849617a41894b7586920a0417882a1168a17425b9c84b008a27b2563c84b01222512371cac700f51b761f8810c8ce7028c0164671853a00c2217c03b0c26238a213c42704e210ba0aec30500f900ce0ae80ad00650ece12f83b2898315342a584c10c7919be36e86730ce20f1433746dd8dc60f3c1e586dc8dc71b8c1e386e095870bc45614b7185fa0a6413c4b6f86920a8253cc52914f12db6110853896d70d8423182a081fb122407e45df84ee10a22c3c5df0b0d2da61b7833985320ce25b3c26b15320c425b2c4d507c52d8604c8b6096c7146c1ba832104ee10925b0c0a701a52d7e11c818a8b07047423583f10716103c5ac81ad8b06182a028c05103592d7628d831a96b717b40404b5981b203825abc2a116ab16f42e94b5386de0c825a8c29304b12d3e307843e899b13340b14ab782520fbc55b8ae295ab2a4407042bf95aa17a4125420d841a0afa58cc28916312d3657c80b9817200ba5a5c3f1022e2adc2074b49871e09225a3c3f10aa52d161f8857089070fec241852908912d0e15c8b0b0bd22c02576cb0d15222a22299c38915d913ee2c5824c843713ec10d853295b70a6c56d4ad585622b52571c38f094d2a1e2d0824a894f0fbc54342e78496129c17340ff81fe2b8a5a0c28d0aa52be60178af900612cfe15a80570bff17fc1254b239646008257cc21d15f12c061a68b00967b09e403f84fd03c92cee1fa810a8c3f0a2430f4ae7816a2b9a59cc21b09f6079202bc2b500de015a59bc3fb151d0ece14a83b295cb0fec5724b35876e096a599c11b00412cc628d8a8a965f0b0c5924b2d815e0a6c0174b2b85862aec5908b2482b70a740ad83ad005d2ca62978260964f0dd41904613853a184a592c289074a0942591c64704992c862de85e6963f0b0c1294b1d823618b61fa80d90c592c6e1c1824c96330fd42b84afd85122bf2183c307097903f6306815902b602b405483ad01fa08cc0c44b1784f6109428e8ae104f1085e10b85ec962b0a740174b13852e)) (q (ReplayFast.packedGroup 6 0xa823eec29709b505ae094834107e205ac3e947d7825a2ac23e9c117150905ae2c9858116b205ac55e47c39072012442f47938b6a18543e1886108b20a0c1f787928f8716d41a0804910762b8c41447bd87e22d640d684128c17051c22045a78b4e182a3d9c00700b51e9609483f10f491ec61228ab68f572b1c2e747a58f4a1e5a3ccc147022e1e623d2cac115791e8604482b916011e7e181807c8f33126c5608ae28f2f0e3c094840e82bf14bc0af8b128f2710fc0a18b128f1701244144785856a25023c1c2b512e91dfe045809112611de6045809713651dd654d80208ee327a424d8a5e8edf09bc13b842a89b7136426d825c8edb028c03e476b812e024449947658506118c3abc36705411d4e048874f856a1d1e01086838c8e092a33ec155046702b401640af8ab20072032cb1302aa054405782970ab2097c12c8257003a136403284bb1501040e1198103031518364c68463131d17fe58586470c4d168e1c6859781b229f22accb1302aa14bc14b8613020a040400c825904ae12bc0338a76893b26144df849b81b22cea184c26d17a106a6141845f0541069e08d8940834b0bc41fa8b408323000402a418f85362d320c6c19900fd053e01780b315f1002e2ff818f0eca011c2ff818f00161d4c08881a9034e06440c981a50042158c2c08593031a04245e785850b2e053a0d2c0910e8d063e24d800b0222063c0d284b1061110b60a186728613011400581110612184c3cf8bcf0b26158c01080910ee10eb61c18424834b06940238043093a1e4a0d2c42d034a002c08883ad0ab215de04b80208ab3028c0c881930ac6164c016814302110eb6051860d0fda2f3c2c785a104960ad43bf41a58016044418481a5012e00842b185930c262f3c3cf41a58fae01143cb418d834a06a40c680f91779002e2ff83ad0eca002c2ff83ad008e1d5a24dc0470935080e01089250405126e095818f832a063c3bc82b5012215dc02d43ad875a126c258c0990146148224dc3ad0936011c24ec7d7012e04ac59680210fba158454c8b508937002c216c7c3177e1dd21d6c3ad008e010c3c943ad80160c263c580450f790c1e18483068737137c176430d84da09d421642fb841e17b2102c4a309620e6a0d5c4db00ce070a064c4d916c9002e2ff800b01921d920c6c131170a2f0a064c00b0bfe01143a780c90eda06343b583ad0ea506361fa82830322064c2478105030a062c0a18239021e1dbc2c9846306ce175c15040c98bfe002c2428753023603241d6876a819306440c9818f020a06140c581430446042454985910706168c21385010409002e30980c9091e002c3f287df1792163c2bf87a480170324248848f08a617fc341828300160a6c33e85d7031a0eb415087ab06aa1eca0c6c7ef0fea004e1aa82a080171a0c1418045093a06ac0ca849b035206440c982450062050c1fa810f0b1e164c2c685a10016175c2ac860f087e11040c68b2d061a0c2c3c183a50542004c19582fa8f071fbc29287f4831b06440c983f5021e16343078245032a163c005849d0356126c0d4818d0f421e641858703074a004c17d47058b8a173a381c28d15ed0c3612582a1061a0cac3f546838c261fcc1d687b081930324136827508520e0c341861317a91a0e12685b50cfb164c5e4418d8c261a0c0228bd88193063406487030e0a19f2381c0c90062050c309819103261f943c983f5021e047c045821c8d071f943eb8793023e2f24046821d8b262e0a064c031028600bc10e80c90c260114381827b014601140c88193048a1e7c3cc83f5023e2f24141845f0b9a2a8c34182ef0bda2a82381c02f01462f6233ec02f015200c410e85f315f208cc0c544cb852e09821d6c193031e1f4a064c191031e04140c2818b0286088c3c180c9023e2f242c885a3040602443bc40c9820a06140a1815102aa1e0c0c58193031e01141d6802f0192132c11c851b0f0a109c08f8bc90706163c2bf80e2899704140c281550316028c0c7823f0f420734231811f0d010eb60c8818f04da09d421585ed0996047c33e40c9831a03240318451018a1c0c11740c9820a063400e825f05762f645968233015203241d682cf09aa0b425ecc797177e1dc23c1c6130322064c08f81090b1e1e0c2d08bd7856a092a3cfc7e5008a1e7a5eac193031e1ec408d8a9297a7018c03b4ba3826e2e8a5b1c27b16c517d622d85f48cef0dcc33b47ad85161eb2228c21308a10c96145832480670a7401944e1814e1382074c3c701d12bae575824c8edb1cfc3b64bd184ea10aa5e7c19103262f361fa810c97930fd45e447a597861e925e5caaf04992f260c88193023e0432567c303159d2f1e06387ae8bff2f1c0488195031e0ad42ff805a978f00ec3bc4bc5823617325dfc093177d2f0e0c9818f071a04c40714bc1814a08b40694bbf977e176c2d98b0a977f06540c782b900b51cfe39f803b0fc92ef60c9818f01bd2b8e0948ae297770a0c22f8b0d17732abc1504b4381122d0a5dbc2b51691057e10e815e976b16bc3074bb3874a0f4a5d7c29304f12ea65448b7d8afe163a5a8c2b115752c7e16082ea962b0bc418a4ad5848e0bc4143855294fb2b541264533854e0b22268c2450a6512fe1f78455081d11460628b508897114413a844a879f0a1c58f41cb897e0f3c0e584d0899707340b1c4cb02c5) (q (ReplayFast.packedGroup 6 0x103e20782670541009e0918026882b16d42c9862c804f2c0420a802700761d4c4bb4bf98a122fe42db8565004202444a0897508ae2fda580cb0108292fe61258a970f092c0601d85090ea625041c78b00928b115c1f7894497ef0e3c5c28a96928b14240488944882b048c0138bf70b6e159401085b50682024445788c1116a0e3c284846f08292fde54b8bd7115d2fbe1b3893388de0a82493c27f054117662ec82a091c7115c20447db8122025c45b46f38a122f62368c457126515de09f81848a9b16842e9876488271d942e88aad0a122fb21cfc5d900410c7e26a84d70a99009e01384530826238c091830f071229da187c03b0ea625c2013c41311c6048c2028399048a00ec4f6824d124e0c7c1b98375073e16d42c983f1061e009c1478ae313d50e7e12685b50b2616044f482bb12da0ad4379845517de2fca18fc9ed049a16dc2b28021010610141cc82390aee035c069831f05761b442ff82b1014e1ba41a3896e863f27b412685b70aca00840418405063e14641cf80910a9a1dec3be82210be62952368c24d0b6e1594010808301ae1f643ed896d05760ad436886f3003611545e0818907262fca493c24d0b6e1594010809112e1238e09184050826239412685b70aca008447180911169238e202841311ca09342da85930b0229bc4df88e317de249a2bbcbf701ad13162bb824c863f131418f4bf780c6034a262c4c50a9d2fd6202813e97e308e45f84bf394be17fc4ba4bf1892628a43174bb986b62ee431544138472124c082840514a90c3e2da85ad0b6e0d042a9856508260c3c0104bad975a16d25f7c3f1157a2d640a180f10c512fb61f7845908212e8e1f78459081d0c1e183808096030fc45ec4a2b88b2025c5d149d3849615de2db85650aed263e04b89578042157c3a3c5a10c5519c61c78a970b6a16042c9816b960206240788b5882c30c6c19082af01061d1a019c16b0ce2274c0b0867102d600cc5108957008a26742ff84b1145519c60b58033131e048c338861f0ea624f459d895896df01144bf4671808a25fc1c78a970b6a164c5378671133d29be22c8932937f0fc4268498f82d600cc4e58135129e2edc2da85b70b2615940108085132a028c580802c894f2a5c2db8565011600821f9c753129d05ae5b7816b07e6129c30f8a6e894f0fcc5b7897307e62dbc4f78bd70b6a164c4df43f380662dbc5f684a7053a00c40a1812f049a16d42db85930aca008404883f2894f04bc12685b50682129c4c74bed80662dbc1c7812f17d71e144a0824b0b6e15945f4c091004105ae5b7803317d2010c4dc898302d62a5a5f4cb6f0066010c4dc838f13052f9e4988bd7162b16dc2b2877f00410d361a68b1497cb0dc455f4a9f87de115454f479f81321e7a5f1c09906061db25f0c0930a0e25125efc0d915d927b61c7838913d90fce571894085f30fcc17c855297bb03b41de4b6785062d9a0e6c1cd03852f6e1c68a7c89a311ac2684b6f808e00ca3c9c29704b2057e58980ed02bd00ce3c980331112215c44583ef08b6286442247938c3e1e4a171c37105fa0b8a5b3c3ef087d2cee22c8b3a94ef0fc4575440b86920bc4158840a9453050c57b440b848a0fc45a2855316ce17442d682a108160922492ca7705b91fd630182a08e7728a450b83a51459165e0a383f501b21732056c38d0226165a054c29704b214bc1db80ad015203fc540801c8ae315c430740338066217c3c98b2d10b61cec42c831108b2187c430473b89621e4a188c2b106b6091416e85d1062227d2335c28116dd08de2e982dc8383207c0b8c35b020f2ee45854033806611cc3c98b2d020e0a7401881430fea16842e982dd0f4a2122083c473020e249416e416d896614e2083c84903822272019c793165a1cf439d889b0066224c158824b0b42174c16e847b08ce11e40b6817102de22a445388a102b6041c11b813b0cd500ce426879302820494019866d8ba216bc5eb882280672cb444d834f0e761cf416e847b08ce11e40b788a9114e22841ba803302b619b40da80fe97b309342d88412937b089c4de4215842a14da5dec45907de0e3c5de444b8286112a1f0c51907c12f561618bc295ab0fc456a4bd185822f0a4f3c9e70b6507860f08108979f13941f14b5385fa2d4a5dfc5b50b262af2204c3ef08210c4613485af0bca092420483108bef17842fb80e88f271e4c5df885697932a5c2da859305362c04018498f931e27c255bc46d156d2efe5df8793131e21125e1c06f05cd2efe3c98888977b04cc57547ab8f560a820e0c3ef143106fe0df81c0970b16d41a0841497070e3c53e4b65871e0e244c44b4d97722a5a5a0c52906de153259dc38f126528661c7812915d51f0e13f828114310b9e15a82e68f271e4c3e149bf81b2058454647938f2626fc42a882b04fe20fc54b85a10ba62cec43083a988b20ea259dca970b6a164c338c6711603050c5714af7952e16d42c98ae387e2047455e4ab787120fc408b8aea8f271f0c14b89bf105620fc54b8ab710ba0ecc12f825907421e4a55bca970b42174c2da834108d60da4150826702c22a7a4dfc049137d29de5578a96937f20a44c7ca97071e05ae0b585b492670fbc57549258ba216bc3facbd7152e204a3f9c7e505b91fbe5eb84790fdb2abc16e47eb88b21f7c3f2c5d10b5e2f5a3efc28106ae) (ReplayFast.packedGroup 6 0x184c290814302a212ac24783e908420a5c1c0854502220eb41fcc3f9008a1d363bf89410aae25d21fcc0850042158c2af85930b42092c02283f88a8b062c2a28308875b123c1f48151052e0e0426e829b028601ac1d68931127624bc494893509360b0c1a7858f0b8e0baa210c105091e0fa400e8613005e018c210807704ae251a1d6c5ff091e0fa40a8814304da09d414b838103b62fa42b1855f0b26168424e824d16620eb2255c74d0e9e0114255474f8e9e01144b9474f810a1d3a3a6c98b1272271c4f6874b893618262c58bd68a43041400e802d07ee018c247807703aa14822cec973008a24e22c2c13507de1154304455780422a0c24d43e789aa136425084ad07cd12ae091859c837b12ac0de4521827e060a210c063091e01dc0ea81db03160fac20c842104f20aac19b82ca87f31e0c24d878487ef00b40c4830f80c60a8e0ea80768433025c04588cc83db0ad41588978838f003457e41a780420676541862c821b16f42c7400b821a002c08f830e821b002c58d88ba803f046c2ff400b803e002c01d80371306046c5f340a5807600dc498401f8016041445e848f014a04343a98111031608e400f803b026227a43c289f31616142c1ae89e6821b043401d896d13a60ac44b640a5963622f4005848f021a00ec0ce80a50042157c2d0824d07062d9a052c27b01060c0c0528397083e0c8c15e84b300fe0864290419d92821dec3be810d020a123c0818185033a0e0c1ca8397049a2b842da85b70b2615940108083174e054c3168974833b09ec2478103084e06140c5851b045a29ba086c03b034d002e005810d17ae16dc2b2811f13f9043645b82b10fb6042612585b70aca1f42005c8bd16f20e0c12685b70aca16d42c985810016039e08f8be880170e5c1ca838304f60414247800b02ce1d243a5874d023e22bc570802101062d6406c80e303da071c0ce810d02120fdc1fc814301ce061407c841f0b0a0c8c2ab82a305792de65bc8b1b116a01144564b79891e2d9e04c80a496cb00041e740a584f60c0c05246198366186245ec8bd1636129c01d8972917b129c45e8b1b823e1d4a58ac09712f12c0e01d8037136d2b0e247842708522c0c0c5818507fa151426183e28c3306c40b2447d893e186423e4775812e1dd42858ac2814b01ec03f80a507ff07942f683ff08492b760a18abc9517142c18c4a6f9606109c0b28a8b01da0f8a500c25f04ad27b608d898a937f123c58344a7894e009c0918a010c2626fc56e808b0042157c2d089ed049926fe0228123137e28043098123094e009c4e28b6514dd29de3a989369403048c2538a0114ee022c010855f0b4209341c48037122d29de0228a018246129c0138a01136e0e2452bcb150499280609184a7004e29da4fec7db0041112e1d0844a8a27144c2a544a7824627f4253812317d601144fec123004e27f458d8a0093fb27f43098123004e295c54b838f0b6e29bc2b28be91275295e0918a01804e1d4c494457788a615da4feca010246129c4fe8a019402048c0138a5716372c5454b4a579402009c4c14a01808a295a0a9c1531401295e0918105004e101452b803b118604fc2448a2903092b764db89ff1375261e5eb85b70b4215942e9802105ba020c56e898687d3136426a83e894ef00ec4df88d094af00ec4618b3b11a928060ab81c293fb00dc02288de930b00ec46149498ed62e324a1c5ff130907361178188832f065c0e646f1810601fa338c5a1163512be2dc855a892b050c24d40538a1208a41044027804e014c339416b830608e424a4053804e050c4a4861300a6250c11c86f1095e048c4a480270c2605ac33844af804e048c3098949028605ac600824d0b6a164c4df84ae8de3009c309894908a6048c0b586f09287300c12685b50b26280409189ff128525264fe8949140708e4249862e929304144fe84050aee014c0138137165a114c4a449fd804e014c4fe8123028604143098b2d080a280c11c8a54940725241f88a03177e2a5a501ca0308b227ca4fec027165a014c2298493024625261f88aeb071e27cc4fe87f3129128065718a029287250c50049ff87de0e2422a8aea82d70fbc02989ff04722c041268aeb0b6a114c22a85810b2605ac0d049ff87de300c5378bfd15d527ee04b8b78928f076c1c04943952e238e2c5849a8a7b0e945b344af95c627fa234c67d0c260a5c3ee8b13015e09640a884af1501014e091853d00a6009c30989ed08d114f629e8123004e184c23780530de3300453b453d80a60fbc09186d109a22fea22bc5250de1103e1c78bd885cb14244714053804e184c0918027165a01942d5845712860e3c54b85b50b5a16dc2d083410b7215942e98021081e0b942378a5712ea0b0c1e7835105ce000c0298a9285cb2a5c2d085d30b66172c2d685c3071e2fdc575801304d2295c3c182c306a20b9429e832e881f29942378367081d250e4f889fb128e11bc3f2801288af009c59685ab0da2115c1c78943180e004c5fc4c078a4a115c1f780270bae18542168440928727ac4a18c058fca1d92338c67113e1300e1c783891401191e31386470c4530061c7838913fd2ffe2d985db00b92ff622a845714d92fee1c781a087cf0e741f34b8595320c5a542cb85049929ae1f78455081911a612685b506821b44535846915092c061c783890341)))) (q (q (ReplayFast.packedGroup 6 0x9cc13682bb00560fdc0c4801d0136033c05980ef059e075c1684065802a184c0328829109e204c4228079005e02dc424835703da212c180c7e5035107b60188151002a20a4210825f17aa210a03cc015102620a414b829b108607b44244065860609ec00a8079006200bc0a180b7016601940bb85b50b262af41f6827882ef092c58682b510410196309801500620544210825f03b605540a1849b036e163c1c185a100c905560bb883a80cb005412582af00ca2f5c386406584f600c40a8842104be0414561848f0192184c0328af9084a0c6c1fe837d09862f3a065cbd7102101e600a82970196036414d81db00ee055413d816d0bda079410283ff02f20c3203bc015005a02d4059807900ed076e1dd883080f303c45ed87370e7217ca03bc261002a184c03c801d00ee076c1fb81b3092210741de866f1042228c60288a48197123c08281d504f6005430980cb028606dc1c183ff02d9032e01680b3013a0414247818904ea0a6c14b830304f6005430983f7003a033c18080cb0777206c43a83ad910a0e061a98bd481970c040658177904a22740f6887e81970b3c0658819103e1c443868357045e0b0c1be882708c61bea065c0d906060e045eb85b50b66164c2bc8bcd019605da1c0c7330e6208bc602889e82ef088c1ab8176860320ec40888310e2a1c4c1178c05107908fe1418281113908d623a88aa84270fd42e641ed86d22f520eec1d1003906de126858b036d07560aa802d042606220dbc0d909362a4c0cd882482ef01bc06040eb961a0e345484065883609e200ac4a7002a0194075811f004207b434140eb81222c52032c4b100c9005e23a8012802b019400a865d002a005c07540c5805a03140c440eb80ca0054075806982a20414247825f0cfa2cb4051802f04da09cc13a816d0bf217b425984a30856109416481a302ee0f7403481dd0379035e11c837501ad03ae3398065823e0194253874f00ca129c3a9893880cb047c309806502860fe408f801501d6156411f4163899a058c21340eb95b603aa063c2fd04f60dbc06340eb8c26005403280eb0996050c11a81b704c20eb40ea830109220df4181827b04f2105c0b043018c26050c1d6823504f605540a8818b06061f74017861304f20ff41dd825d00ce0b2c25d8b3d045e020c010855f0b422c34494860d130d075600a8261005e184c0328143036e0544181827b04f20e041fe841b068a0eec12e8067160a0c8c04180210abe15742d085d1161a06a44c641b783aa26da0b6c27300560202075c48f002a097c03281550286184c11a80eb04f600bc1808ac303160e0c1ca8397049a16b42db85650042020c13d816d098e06dc0d78ae1167905b613d851b08560fb40b6430180ca03ac3098143046a0054180837d06060e0613d827908360582180c177005e184c0a1823504f6123c12f851b070209dc180842516da0f742a443818c26050c11a851b04f6123c13c8aa107da0ff420c84c301920f8c272816d0042157c2d0814f17ae1dca0b6caa301222af449440eb8c2601940a18155002a00ac0b6814301d608d63b582350042158c2af85930b42127458583e682db26fc1c1816d049903ae139826d091e05dc075837d02c2085c040416d8b6a16dc2c98565004202441f3892881d709d4139826d01d6146c2128323072e0f7415e816d0a91019608f8b13002a019411fc10504c10196589801500ca098211ac943125105d60cd86fc80cb005458980310536019413a827304da00b424783f70312033c11f8175036a08d40eb82cf06fa01143bf80210abe168412582af05a108fe00a802d006209b413982750536123c0c4818507ee033c589861302ea06d411a81d706fa08fc1f183bf096e129415e8b92847f09cc1368383083e09340b0894882eb084c139823f01d603be059851e81d709d413680830136008428d855f0ce21092067c213036603bc11f83d7084a17b428d809b00fd019625387530b39018e22f83d2802b047c032806308d2184c1c080eb0ce605f40ba86890d0e00541e483c30d160f7c34240158ce605ec0ba817d094e0054051802f019e020c010855f0b4209341258383160e25f21f4c4b1014600bc06a827306ee17e404084a309ea2c2431e85488703018c00e83810cfa01cc03a8151037a028c01782730bf10e063398063823e0e040318065008a050c30983ad07d22634494845f130d0fa60a18b0d0b6a16dc2c98565004202441f3c49b12750eb64e289890e9624da1c0c61300c6050c3a9874c83ab26ec4c1818391c62c3203cc02d003a06140c1849108a1018e08f8381008a00b4032806301e2040407d83ac80c701e40168b1300ca184c00e806307ee01dc0d981d503b60ef40c1841d0cde29da1c0c03104e601943098753070101e6018829b00ca129c30983e700f216721f3c9c31372262c4e389c107cb0d3c5dd43ad875a168c3c4878715cd0eb63ce879b15cd0e064b8894112ea2c3406c85b50b6e164c2b28bcd0042032e0ef86f0818f146c0b04079810a00842af85a1008a27bc5868a6880cb129c3098105003a0eb4596867d00ca01d403984ab02a206f429c83e7091e07941f48381150212a425c84e9098608e41f2818b083e152c06380cb00f10f9e03982cf07ce2a0425d84a90f021f543f882bd056a0b0c36644ab8ce60eb6082801d094e) (ReplayFast.packedGroup 6 0x25740048a37031e065a0dbc3cd01bd065e00a8031053628f40428015147e00842ad85b9165d063e00a8a3f146e050c24d858f0b7a2c941618adb147905b62de823680d300540348101823a048c4204069802a00240b68101032206dc1f7838b17461804551806882030054004816d08b2065c14d80310286063c0c8838b1746180455185c50a7a04020cbc191032e2e8c1c581b7818a21020cbc459050618041a085b90bae065c3ef89a3048e2b1c0d483a5065209420cbc86b008a269a0c8c86d008a26a20c7c3ef13ba21044c0893f13ae11540428289074a00844e8843e82f30e2c2c2416d947e219c4d289d912ba0e2c042858480cb021c0cd8054801300540328009165a05b4420886710d6116416e85d10b1a028c0168133092905b6032812300120194202816d002a05e4596818f082625920c7c459128a293c048839f05b905e64ae8945148905b608280538472124c52a400980ca00540048841023a0194004805280d32b745894053802a219c22c8283105a210440b8087033601a4249887305ca169c029406995b6005440b8841033620b4043886706d201bc435806904be0a8443285d10b9e0b0c2b985b90322094a034c015102e21040cd8105003a0744357400980ca005403489d9001225720aac0d91799002600a89a500de04d404280210abe171c2ba855b0b72158c2c080150f8a1f244a2819b00aa017400380010012013c15b806301be0e1456d8a3d051a0d4c17c85e10c4a072c1e782eb03da28da034c06900c90316022898080d3005409b8045125a116400a8045012200842ae85d105ba2b6c4d34065802a0194596806912c2277c4378a4b02620244010856115322dec2588a4680d3041424780690cfa2a040a880c480cb00540328a41175626aa0a7c3f5019f0244057c21d15790196057801507ea219c4168841102e123c03281b50366021c0cd811915b6033c14b82d0819f00544328817105a01bc082886b059e0b0c0678143157a163c2ba85bd16ca0152067c1d507ee06240cb863a815f02bc06741018936275a067c48f020a00544d289d912ba046c042806f0042158c2b085930af2126c0a18031005a062414d809d04462b1451e40af891e00540828065036a06cc022892d1302047c04880210ac615742c985d109361d940a181cd135d01960578383020a123c0ea814f04da09cc13a84250bda05b404080650312033c57340af820214bc12f8bd3015d04060c78015020221ac40b884110ca0fd406c82c30506066c08c80e30af6160455185b90bae042c128843905b904060228015125a260405bc11b01b2018e048819b14720082015c11d16b10056309806300560054427402b816e018c00a8813108a2cb400a88490056213422c87f2816f018c00a80b7108902e609089fe816f02dc03180151052204c3f58adb109102de0158063002a213203cc3691775018e03180790c26005401588a7145219ca03cc0150c26018c4458613002a018c41d802b114e2a5c2d085d300f2228c23587df1792227203cc613002a20ec412806f06d20b9c1608adb02aa0a5c500406380f2018c00a8bbd110e04744ff406380f2018c596802b002a222444d83e5114101e6031801500f22fc41c7811d16761b44446407980c6041401580151112208c5eb8c050b6a22a42c98a030472124c0a1818b0222126a031c02b002a01e40788559020a018c4448875110e0e3c1d2845507a5018e00a80790ab2041408080f1016e0a6c05c8379036e0e941c68062816f005403c8105016d05de36e8a9303de2f6203ccadb0056005403c81770b6a0d040bc88871112047454f4179802a02de0bb85a10ba600ac309823f016e05e4408881f1042208c22a87de816f2c4c0a181bd15ee0d3c0d488a080f3005405b8831110a206c0ed835300f107b614b825f0582095a05bc02b002a02dc40f882308b224920bccbd702f2168444d88350ba60ea205bc613002a08fc0158bd7016e16840a185d3037a0d3c16e817908b20a5c12f825717a220e20decaf7113505e65eb85a10ba60d3c16e845910722f5443e40b797ae16842e9857705ba0a841b4883480f30a5c12f8bd104ad00ae0158079020a028c05b802e80f300ac03c8acc816f09d4139826d0cfa028c01680810bf2081427a830d02f2109203cc02b016e0a5c015807904c20074039807504e619f40de80a30bf101e60158079016f05443394079805609cc33e80a300d201d403981bd0bf101a6051802d00d22ba2015c079005e02dc0f6802b002a184c42741ed83da00ac00a8813108a212c4148369060107b60158079002a204c422882910920d5c0f643798e461c840c7430f84c20c3c00e42d184be10820ebc38d176501e600a82970536076c03c802b823200aa0dbc7370e722be203ec4fb093501de0cd80e280cb041424783f7003900ae00a80650c2600ac018802f028601f405b807680fb02dc03e40ef8562207203ec0ef00fa0a0c146888481df20ec41288951686227203ec2450e96207440f80d907ea29d2015c01500ca0a6c01580779052204c4238b43109100ae3098015052e0a6c0ed815500ca0de401581770b6a164c24a801500ca0a6c1bc829703b600ac06c80768057184c00a827504e609b4082848f03aa00ac0168143013601f42f68425070606da015c105091e075414b829b04ea)) (q (ReplayFast.packedGroup 6 0x552062c2c304d2099c1a780c50be20cbc21a843b05ba2d5412840c58586099c2df85d501890ff6142828310190e1611c838485d7053408d8182837706643e341b9801206be1e0800a831b06e42ac8009035e06ec0cc87a7023606341c6800a831b1dec323818d0fb106ee2ac800905d61f1a0dcc3ff05361c9c14d80370ab200243b341af83321c9a017c02f033204643d3402f805e00240cc872703321d9c0d7857307f906be2bb81990b0a1d9c0a6802f0372155c0dd8165095206bc24784910fc2139c3f484df0cf115de0cc87670b0a00bc3d38b1d0b1e16845fa83fd091e15dc3f045738ae600ba2c2c55703321f9a017c75903321c9c3df8043005e0ffa2bbcb0d0f8d15660cc87be8aaf15dc1fe85570ab21d640cc87670e4e15ce01b83ff004e1f1a2acc0090ab1155e5c58557008e15ca2bbc48503321d6439387bf053a010c56683fe8ae70c043e3455980661eda2abc3010e39152601f87fc814b152440880a5115915262a487f7007e206a2a4c0a5008a22d22a2c91d101e011446b453d813a00b2295c62305722ffa290c0471481147e0198b288a27266c50f804510b9135626a88591066012444144d589aa265c02389b289f7011446344f7807e1fea27ac4f50072010c46844f5933600dc47a44e99066220c01f880489ab010c26a44d7808a011c01d88c489ab011450d44d3893a220a251c4bb1606128a265c0091012130e1a689048977234458188368973203401f883a896f135426b8546895700dc31f44a58076231a251c03f110d083e10781e4893b216402088048937126c170cb89008e0b8224dc853140e00ec4754495825a161a234cb5116420f3a21fc2f1069210fa228c3990d0910fe049843d85722dda219c4f70a6106f61c781bc834b09140d24421876623e220fc29d1529106e3d68aff152d0aa635c81e70d8906b61588b970631009634f80250ccd00ae01581ad0fa507ce4ad81f3142508065908b7a83fb047431641f383e607f45178aa5096223ea0fec86303e607f4596864511f506f609a81bc83fb28d4178886301260ae41a38b7683e726844318045144901fe154807e83e307c40f581fd03f6194a0f8c1f10c92080435241f183e607c432843bf84f60efa20cc2471631105e14885f48803044c20042e381620b8a1ffc29b0f290ff60cc87e287f30a3430841d9863e076201ac28d00690fde26f86e087d301ac06b43e787420b0419cc52906720a6452c43e585322ae21efc093153a189a19dc12b131d09be137826d0dca0cec21743dd8b5a16e421743d78d9e1b3416b86d6879703bc43482b3102d03be15a80ee878b0f1437641bd837a00821e4c3c502fe0e2c42043c587120e3442643c396aa1eb21dfc51b164d0ef61828bae8777081421243a987de116c3eb439f814e1eba1c2c3730c410dfe13d8b5c86f3044c2cb434d8012002a187c4d306fe17da0ccc30f033200ec1a687590eaa1d241abc11b01b2002c1c68062869b00bc14d42138286036408c821283330a6c187818d0e5e0664398834905e21c34194c2b9012a2dda187c30f0f6e011c38e430f80121c74175c03b0ebd0666182819905d502b607a80ac831b02640c6430d87f609ec5b84301801200ca175c0a7010100be0cc802e85370a6c02480470e250a6e14d82eb007e00ec389429b80120a6a17cc57f01bd0bae3a880450e0d05de54b85b50b2604741c783f101b205da172c0d900ed07d60fa86dc85a309ec57242b7968a16ea0acc159053a0fec242844c85371e340228718831b0c0c0c6423789260b1c16283b1076e08da0bdc08f02f509d62a7854b09ca14ac0e14237845e0dbc56f84bd0a4e144a111c3a107962c7c12e421d96662a6c18c41ed872e2e020edc119157907564fa85d10cd505d61c68174839b2ffc12541cb81022ce41a141bd972a157a0cbc439093506461ad85d90c4d05f604a817b8a1e0c620b6c1a50bc60d3200ac3c104c1002600480150e3e002400a816d0f46005459687cf0eee046c0a784b10f9905b600480150f221c7c0048015008a1f2a0a8c11d07e20e2c2358ba10541002600480150c26258c3098015001221c4309801500122784521811b0c26005402289ad165a29342588a49029f024c313865f0ac1002600480150e3a00543e38199002a01143c7802f814600bc1398080816b0a24292835105860cd2034cb9b10c900260348009014614bc130867d165a184c051802d02a22a0405a801c81c30fd406c8bc4818b094421982dc816b05ec0be83e88167180c0d44069802a02cc420811900d102ce00a80b313b2005406240b3823601a2042c45f02da2cba034c01500d221044c0804513b101a600a8009010a0a0c0348297162602d440b886d105a125422f80d90b1e02cc2bf85c707420974160836900de0bac1e283cb01c102d65898143002a01140a7892c80d302141418009002a01a4436886508be0e94059801500620a6c4358865074a091c22f882d05061f7c2e885d70b9e18542dc8b2507ea2c64196843c8167050c24a858d07ea2d3a034c085002a01a40048191037a00b4018829b002a01144d580b5016617cc4d38261059e0c3c0c4834f058612441be86d88323050c0c88197037b01144d1419788be0a0c1d2818f87ea185c24d4085802a219c4d2895d010a063c58981430aad063e00a8867134a) (q (ReplayFast.packedGroup 6 0x1842014c07f0046126c01484cf09c2027442b84d3108a22345eb8095044e08242da409d807213944c78a1a80ff008c24d8029001a133c03f84d3110a0254234407f8072139450d814f143900a601187590052184c42b8343132900a61868023093609ec3ac863b001a0a2c240824f07f60c0c04c83bf174e0b3c09c842908560e0c26483950a2a12f4156807f0f5e0abc10d809d049216b42b385b9089600a2272c0390262272a267c81b0072253a191c3c1064512be04b800b14750ed65408ae88647200c00588fe857f0ac415f41a384f6068c267851d06450d0e0ac8652863f12bc1e7420184021eb2171c731137a26520d5c815102e02b4409415388f6203a055c2e304720c7c33c85a9168202ac272815303560ed438941858a5a0d0a0b5c16b03091d9e1b388968ebf301440f460b87ea182a3adc807100a19e440747558ffe2cb4435475188be11e4430474f80122032260c4c116bd1b8e004892081fb1ffc0b3818d0e3e03f4438453380122382040c1df01010bfe479830d11f10b2629982c905fe0c6a367c3030dc51a2e0cd85d10b9e15f42dc80df0d1601da1d2c3f1023a1b3a14dc3a505351d362498b5e8e97002445747498a3612dc2c5473992161384481473782860e84389c48b14f1056614e83fb0902056416a87128e63089411481f28e5f160417247238b2a1c0a30bc4730c2d1c8646d87198012272238ac9070012283a383c00700ed1b960cd82b30dc91bc60cd805c8dcb01bc02e42098b4a04940cd850b041107760ee882f0da2002401d88c88da307744178047132519261f7845f04fe0e2c32481350d9d0a6e006829a8c832a642e044a787e22b8c56086ce83bb077436886e5094e1902372c40508751b460ee882d02ee20a2340cbbd1051196e08d80c68b13047c2ff429b829a0fd42c441dd83ba1bc40ee829b0dca00241a680a50bef0244376429b90720a6c00487f9102217dc3838bd68bef20a400487f9102220ec5eb844f8b6a164c16dc1190c590a6e41480090ff220440cd84d910660ae458581cd0b5a16e421784d9013620a4408819b0576193416d81d30cb5077636c81dd0536011c495839782621d4a14dc04712fd077614d882b0e2a20e441481250bee1b5c0ee871301b21b420eec82b0bee20a4408819b024a20ec23381d7106e113c28d848d0272109c34083970345073e0e781dc8e27120413d841f03da04e42ef45f7905220440cd812504fe026c26c883305722c2c2da85ad0b6616042dc85db1532016c2e08007000217dc5768a9301be095441b838301e20e8424683e303a60aec326470d801222f2383c5ad0b720c343d688348de320b4320c0090c81086610c86ed871a04c459146e58012261221ac047086a265a370c38d09891b4602386d08db320b402389908daf135c41580410ff110d621a882a8da32bb441b46cf88d629ea0dbc1b705c91b3655185b9157a112e22583248d7318b45608bec8d4b16b45eb44a989520d042eb83aa8d3f037c345c3c7064905160a287a486270ae4189468985e20d2418a453d828614f2343c2b106b62dda341c5d10b1a10022cec57500b90ebe178834916ed05661fd848f053a056416a83af0b3919f608c82e48cf30bf45b4420d81b204741f8820d15c516761fd829d04f6167458b46738a1e104430387f48a23144458841959036066c4224193832606542a844e78aea1eca13bc27709cd19c60cd86b08cdf282c01988f28a6b14d450482b512a114d615882b31295086e10d830d0a6910ee337843b008e00e44d28033119510ee337899508762642337c037008a010c4778301140d199e418882d1056010418087f88cbf091c1788afa8ca700dc4774651807623b2324c6010c0a0d042dc85c90bae2c9457782d785ae0a8211dc03b11e906d60da823a8c8b0d9c1ae89e88b632d242d887968c7f00cc433463d823e0464427463b8ed21d6c38d803b0f81189615a81cc8c47147c50746218066214a30bc45910c1184e01e80391061184642b8037132916660a6814711dd12ee503838f1441128e25184bb122e011440444e389c612f21c2ca3b0076240219bc48b07090aae155833684eb0c7c13a40638262018a09bc1371289039609280e48a43148443741b383661662306c03b11f9180e59c8abe8bef22342fac5f50a8a00240f98049008e20f22fac03b007e20f22f6c4cf0345178e0ff8a928bc300e448e45d9823a1ef2227c44f102113a6441883309d20124004885887870f0c16e45c581222cca168c30305a117061b08a8a8b7f0bc41a585e880270a0400940178502005a26cc4d90116023c043881c8b4f0ad44b644c3898623d22cfc305014e17e22c4c2890b8113663b58811012a20ca227c82d107a20c4602883a84172e542cf405f80be082c2c441c385061eaa076c4d901da070a224c44901da113a1b2c3651515168e1f8811d09a1105e30085c5082d16760f6841e8b2f0e24542458b877e12340f68b628b0f183c38141d781ea075a05dc1b5036202ea206c35b03510c5e2d98a990b6a0d0404a850f062e09a420645578226155a19bc3371739161655588c48aef0104469457395a60a822abc147031d139e1c18b0e89530fc40908ab0886b0ac412585b3153210d40238999012e2aea21dc03309ad10d656d84d687ff0a9c1664267886613cc21541558232) (ReplayFast.packedGroup 6 0x80608d88b3071a131416788b683c3200c47f89170347237c2fb88b480c31fec3fb82bf0ffd01463908b1b115d013e0728005009e018401d808300a202540d181e1108e0c0c18683bf1092214423a83c283c300ec15f82cf10d1068e167889080c3018404a8091059e220a030c81b012e0b3c4b6404f800a093c10d803b090a014402780611082052c423809906060efc428847504c2195a0a5c2b9161616cc54c85c110a213841d7884880c3001410d804f0076014408c819b05fe018406c868a80c30a2c0308869047a21cc270820110d5018604c8303061a0efc435801710e5013e002803b00a2003412384310e6a0684436819b01b201844488b0b0b5a16e42a8804f06490186002824f0345014600682471026208440b870b0e1e046406c838d14fa2c3407980f70b6a16b42c985b90aa210bc152806100a2052c0f0421b84360b4c4228b1b13b10b4e08c821b05a6066c16b886705ff036455942d784360b4c06c82d68347026418181a304c2192a16bc19b0042018c2b1855b0b0216e434f42d3910e0d3451f42bf871a066c08c86fc843725c44a0895d0dda206a072c431000a039424d821b04fe0afc40487fb0ffa03d4586838d08f204942da85ad0b422bb42aa85b90ba6000c1ea82d704a50afe218800501ca126c10d827f049e010441f885d161a16b42d085b90ba610bc19283a1057e127457a8299047a120c0f942bf849e0c3457a421b893600ec02388f511b22c342db85a10aca174c10d423d86c211d4150421b871a04c459984c5010623c418182ff077e005c0f940e990121fec3fe80e90fed03f620e86ae81cb126c00280e501fa215c104c84503b702b444340fd81f2245c47788df122604ac37040f9807213944e58a1b0dc2287a072c0fd08a6001424d80f910ae200c422888710360e3407280f50af616042be85b90b6a17ec217824905a60f5207ec005060602641df849b049e068c07c8857108a221c40d888d033611dc13086ae81f303e448b88ef11be03a445a40f98072139426789cb143e0244075c38d164503a607a8125033603aa038c11b0c8d012e21385df16b500a608a8752803f0ac4047836515762ddc2a2880704d20f940a181da800b0824014801f0012093c00281dd008a1ffc052804b00120294274808905721fec0cd821a809700243ff830d0702201a002c209003e00a4218800501fa047c21880fd001222cc04880210ac22a6416783850566053c2e08738800b02f413f800902ce0f04218800b0ff6012c06c856d023208f425a87f703362f5c54985b50b5a16042dc80df01d20954008800500e203e2104c01f001200a4191401f849e007c30f8adb02a608243688049008a214c42c88151686216a104c01f02a62b6c30f8209132a272c50388571436253c50e811b0c4e2a6c3d04209803e187c15f801f02a62b6c30f8209106222141c0881a84132b6c0218115136a26cc0a7893082a709ec181841e803f00a424d815304121ff446c88f1003e22c2104c49b061e054c12780290412011c26987fb16e6049402382b903362c2c04a85b50b6616842c085db1532174c02d85c1000e203c06f84e102de19ac403430f8936054c014880311be23bc0acc913024e17fc45a4153849e00a4104849b0eb218ec04c830d0b1605640a982070ff9054e0238153100e1fcc3fb41598052126c0ac88ef11be049c17ac75311690afe4d2804310cd08262c28ad7009207720a9c04702a5081e023819391b20e5c32141598e4e056440140298052093c01f81dd0076064c4208119102e066c167886907960254100886b060a138405388730a1617042f585a50102081a0c9c209005200fc01d824f03ba064c4098bd7056a16b42d985b915321eb4424839f09c2211c42881cb812a17020c9c24f03ba12040828af3001a0a2c1238431059e072c06c82bf161616b42dc81930aa20954027c04f161616d42c080d90232066c04a82e501be1a1c1c882f5061d0afe06c800d0516091c39682bf17ae04640cd804f0b6a16b454985810b720e4406f82550f5a0c3c44784ef0b3d072e40e82b1049616b42dc842f0f5a0b0440f8299060a029c0e542cf84f6026436742bf81b215443524209805200ec02088150052010401d80230936093c01f81dd0412127404a82b9161616b42d985b9153210bc2e081f309c22bd2104c0290046126c127803b00820fec13d8b7115ea06161ee8bd6813b00e44224029801a12040148209013a061442288311106219c08c808f05620afc234824b04d222142d685b30d9a2a6429483651119086e03781cc830b0f0410d84aa813b0274433809d041200a40118481078204145798a3b13b22574257811f1666053c2ad8a3d0b720a6418280a7085e17e41608184813b0824014809d1106211440d819b012a1c9439480bd02ce00342408247020a0134579856d08d22f5c06c8119152622142d68551070e0e4418280a7009e127c27785f8813b0274014420984120b3c1a1c4ab10cd0b3e0118209005209ec1e083fb014a086c4188a8f0759086e011800a84130824433827b07f62dc412789d9147a25740cd809105860c0c04c8ba703460b3c327420984f62cdc014809d108a206c0cd8885017a059c24083c1049e1014218804d0ade0b0c30d8303013211fc0d18ba7059e1ad204ec023035d00a6014807f8c26))))) (q (q (q (ReplayFast.packedGroup 6 0x1522027c04f110d02360468883012a206a046c097012225b2044c4ff03c9007e160832e800b054c04481db0086080404481db000a0ecc0d5801f0012287c4e5808d143502260d5800503b6080442283b3110e220c40d8089039508060ed8201008606ac00f8009140d08060d5886682a7054c00f41db8356007c0ed861f1305076e00283b30356007c100820703b6049c30f8bdf136d081e00f81ab0c3e2692100c0090c3e2652002c1ab000a007c0048a1510ea187c02189b0835706ac00f8201008e187c3c54201801220fc004861f16dd0786024800910a506ae00f8adb040e078400f8153040206ac02483b30c3e002428941ab961a16cc54c8049001206ac022885883570114004885b0f4206aa100c1e10402007a103c1e1003e00240248205808a214a100c00500920024022885483c3007c0a9861f00121b640ee83b30012080421a81e0840320dc023851283c302b4415414b910e137c446401f82960b4400f41cb871a01bc0cd852a80ff244c01b8882809701fc56b8584803f012c0a583b30946072c00f82010516220c0a5801f1006012c1d984a30436206a0e5c01f0096061e1a188fe803f052c16881e1008a061c40281cb029607841b183b310121fec58685b3153216d42c9804b07f6012400f87fc83c3052c0e581870766012c46187f9043223420e5c187009613ec3ff4187807e061a0cac849161a22620c3c04b030e00ec414418782960ecc025819509460e3406c8119030d0656025803b105902ee05d84c682eb046408f884282af00fc0ab414b809600140a5890d10ea00dc4d8414b83ba052c0abc0451001052e01f81dc81f300e446f40e99226191c45a40df83e6286c3ba8a1c809f2974536877514c5012e02782d10095018601c891680b700842af85a117ae03ac4a0404b8096013c1d9805b1006237c48b891311fe04c4370405b8096013c03083b300b603a406f81a114ba29b404b82b106ba142c10e40e993b228ec522809706ba142c599856115320c64159895c80c3012c02783b300c203a407c804f0766012c030849a81d32114443885710ce0e3407a8125032a2e1a030c05b00c20d3406fc11f01be0e345f540df898a1d4c4b6406193b228ec04b8b330ac22a64270895d16f628f202dc845110e219c1c680d902322a4c0cd881a802f0e345e580168097013c168804f00b6018401d8207069a012c050c8e1072e22da025c19901420444025811b11d21d2c28584751772025c13140a18bfe1b84457406180b6013c24d80610076240446d88b31216025c2e282b30c821582030c19909c2012c088803b120222cc0a7890280b7016c02783b300c2138424d80e902961b9c1428b0d0082168442c81f30ba608f2030c49b16fe03a40308041107d01863738b0d0b662a640208859049e205202dc05b009e01841328281050a201c40282b106b617a4280850b066e203a030c0a100c204640a540618766037c270814b01de01841258891103a16d41c6872e80c30ac45dc824b0b662a64030882103962292030c38d08ea01840cd882681bf22644248175103d02861d980df022206640258119034221440f08812809712140ab829507f60b541d98b5f0be60284025820503ca17e43b780190a2e09641dc830681bf037c0a5c847102602540a540df869e03bc12585b50b6616842c08a990ba60a8406f824f00aa2242127c09516a1037e077824b0b662a6440e882105e217a45a8838d01b2178a02dc04f0ffe210408c8869076621b4242805b10d621a41fd83bd09c221cc15d83cb0a1611d434684230de9016e142884100b6205a027c00500e20b3c02780050782037c43a834d146d037e1e080df069a183206fc86510ee0ac412585b3153221dc40c809516f6170443c84e11101013e002804f13c621d45298a37023617fc4b3404f81be013c01d88dc809f046c027803b12221b8447e40df90ca21ec421838d01b20464549819b103101c60388ac9142901c6038880100822152038c0470ca1013e487803b10ed001603882a5049e013c0028153057e0b4c02180de85a7272c50f88571436281c046c11b011a03aa15fc983136e265405689a4849f01c40a9804f049e077402282a50092214c002851300e213a40d58b4315b6216a152c00900e30a9402780050946080408c80711196200c04580eb11fd01c602782a5000a01c41fd820102320d0c251838d14ae09ec05282e5151e15ec44285b90f590a96027824f03ba011401f800509461fec08c80d90ffe0e340c3ca9303360292038c187009e001403884a284030804422428b82621de40754071814a136414588df1226200c47f838d00e10a2e1a1821b09d21bb44f4421b961616d42db85810aca086c01b8845071a19f210dc9830b8a20c2100c8df006e260a0c3c04f049e0774024803f008a1ff4027824f03ba011401f800507f6128c27487fb0ffe093c0ee8363161a16cc54c85b50b26011401f801e82af055c116818683c311d43f941b7823e263a072c2f1012a15ca027c61f009d037e104886680c31bf4439405b869e025417882b316f615cc2f5858100ab036408c819b036d01460cd85c500c6139c2af404f809e0014072816703c2132c030805104fe046c10080910b8a066c06c85630ab6157c2ae80630b0216e42ba85d101be0f341e382a104aa000402d82df00a9) (ReplayFast.packedGroup 6 0x13c00f8835008e2662027c01f00fe013c442803700122452027c01f00fe013c022807f804a007c41a89b500760024467404f807e0024403401f809e01fc13d80bf06b2007c012853b000a02ec29282410e62038442b803701bd038629d84650d9614dc58484330361037e29d8731048223bc16b80050d8e14dc5288221005902ee002816c809f0024002801f017e01fc06f8025030e1494114827b0a7602ec1e0845d009e06cc04f81a3100502ee29d837d000a061c146852506b202ec088800b1006221c422809f01b20fd416d814d0ad216442c6800d0be2183c43a8335088a097c16083a104b502ee00281870a4a08a413d83590a76099c363800b0176200a06fc01f004a038203fc0bf06b2007c012853b000a0dec03f80df048208ac52f8465143508ae11483590a76142c36284f30d8e14940b6cad9144502ee04f80bb0cc901fe11580bf003e05b4004807e82db0b4c122808f0a1605b2169c00514be0b4c445422b817e007c012853b06f6001407083590a76281c5218465045614941914187911600dc004891a81c300240c340bf803e009429d80051376149405f899508ca0b8c07040bf804a007c4d280051376149405f828d106200144dd898305be002446542d78a760df205fc00513761174004800b1061007e012801f08f6059c1aa853b0482089c1be86c2806b010446a401f804a007c01a82d70a760014430882b0a4a02fa16bc009006a007c012853b000a12e429282d7017f0df41aa853b017d0b5e00284b90ff20bfc41441df8ffe00fc41641b38cd202ec3654035803e0094002846310c20024002803481bf090439886c2817f1c041918537044202fc331403588c612e200fc025000a077c0d9800901be0114140835503ba0a8414b852505020d542e7801f006a170c0a183a10bfa29fc12e41b383be009400284630365077e01281df008a054c01d82d71185077e0128045094906ce00480df808a267a012c0250962037c0d98a3d14b606dc44241b3804a037c00281df0366223c44e830d96d6207a0d9c02501be077c0d98009061906ce02381b300122dac4a9430d808e289a0efc86b008e077a0f4c3151532175415041df8012282a0d9c005001228ca06fc1df01be1194292853b000a089c07041b189e606c40f484cd084903860b3814701c229440d94211828e0b520d9c6cb0366059c0a382110d410a2e232828d07ea051c1454233846628dc168c46507ea051c20c858684670a5c23285250465037e01284b101bd0a2e2b8870284670fd41fc40df8466009406f800910ad037e11980250a76002408f80de846708cc0ef84630a4a004c2eb8615051a182a00fc29708c60d5414685250bae173c01a86150b860e84381825d04d2007a119c1df004a14ec002823305a2080c23185250272046434b423383be00941198009180a24f2119c7190049080e29b8a510465077e0128005061a0d0c4f8888b024a089c002828b12ea02440cd820303be2f8a189c0930c4e2a6c1894343861a0014023887108f6011c1a1434d977222521a1c7f310490c360128005061a0274168886102361d4c4ac430d800a2754168c009004902760048a10804b0094168809d042b245450e80391109038635082150d3102761688025061a149414680e108ca027419bc59905ab0fd416a8400813b027446f40e1861a149416880250a76215c4e580e104f6046c002813900b21664133867a81c3009416889cb10ae281c122830d051a286c178859901c10c361688025000a099451142ff87ea053439182da85a3009400282d105fe0c3c18643238e020854361430f8d061d92186c005004a0b44187830d10a50c3e002802505a200ec475830d980a190a183c03b10c10bfe01282ff11b2011c3fd42ff804a0104172c03b107d0b4616888f9008e2032168c03b00822182012c2cf00490aa62e8858d05b508762a68b0c809f10cc29884f307750096012804f10ce091444280051116220c1788803057e2112027c0250a76013c51e8a5b13d6299c285809705620872027c02505a20aa4292828d05a6244c0d789e90a76013c22e82df87ea053458e82d58b2a1102169c11f0ee90aa6012800514be0aa44f842d1804a28ec15489d8804b0014168823f004a2274435888f054b118c5dc402585a214ec002835505a6118c2928025054a211c00b889106ee1c0410a8a510c5d0a9600282d105a614941aa84630a76142c1bb86ff09e61c02012c0050a76059c16882d30a4a118c15288690ffe0bc428582d50a6e08842798a5100490b5631b82be85a721c444a850b056216fa168c00500760b444818923123e118c1418bb885a300ec0b3800505a20b4c16a88e105af005c00542d588c60a045dc42d3854a0aa41c242d191ce0aa437142bf852203641fa814d02321732145c28b14bd0aa60988774809f013c0d08131110d0a96390803b10810a8e01d88f085171dd453242659116098e01c891a8113022413c411d823a1ae211ec11d094d086e0208612839312dc56541c388b2070a02fc1c900bd07a611381e884330d3c50542078bc22232100ca3b069628f203dc0a300f507be1a4889e836b06d415141e98d7a1aa40f786c883b700ec023868711e1072e0f98041008e203a0d5c1ab05521afa0d5c1ab03f207bc35d41ab8d4607a4353404b8096054e36b84d70092)) (q (ReplayFast.packedGroup 6 0x664028827b027a21cc438886b06ea146c233834f0936028c43282c305921bea09ec199027a227c39980a8827b066409e84670fe61c440548826827b066404c87430b1622aa028c02900060014034823f033200b4028887110d621a41a7849b01462194061c2c3018a030a028c02900060014034823f027a09140148003000a01a40cc802d00a2028c0d884670fe6207440c80c503a901460028050829f2ee424e4069805a00a40018727111a1cac03480a98132162a034c005110a220c43382f111160a3412283791089016e0a48214805b00a40018005005a215c429885d10b61d443f98814805b00a40018005005a016c24d886d10d621c4042806880b700b40148003000a02a413d805b00f6227a02dc05b08ce1fcc16e88210ba216bc5868812815308fc054813d913a223c23381c0815308fc02d84670fe62ee440e405b904a1fbc451405180a2119c3f98b7280a30104406402d8052000c0028887111a222c230802d04ce219c44182b10576197436a402d800a099c44588030292219c443846111060ac415d82148053000c00280290332016c01680a30b5601440f980a90432282c5088a05018a0b0c06182671411030e12382f103aa27d42dd85ef04a210dc19740a9833202a41ba87490106047c0b740a98152289c1ad82b10c5616cc54c8acd12a6024c2ff813d063102a60cc80a30152285c178868701262532054c53503fe092c06285b7015215944e685c512a102a612282f10dee18aa051c25f0fba02a2016c0030186016c0148003000a011c29a802d043228345048ba5141628444a5845f05e2024c2b9402d8a6a092c2d085d3005a28cc513840d146100b6051853504960a042d98a990b5a091415d852f005a09845ee86d30e760bc45a880930aa62564062894c80b7000c02d80c384f6014403d81f2817f00ec0c9405b8052014405f81db09350146023802980060014014822b03e500a6001805b018600a452283750a3625743e581bb04f6276403f838303da0c6c15780508053000c133802912ed030e06181a31476049e4ae814f024e27620d1c23b00060014051802d02860cec4b689e917ae16d42c981270ee1016e11d805b0962030e51e8a5b12de17fc09389ea80b708ec258805a80f70dd4129405b800608ec143805b147e28ec230834712ba0aec04982b30cb22cac37580c3146d016e11d8acd04e601ec041812b00b6068a143c00514e22994143826714bd0a1e52182f105620d1c5bb809312e908ee001823b04ef081c0f9423b800a08ec115ca23143a08ac1338a1a845708ac503423b8476099e1ba826384f6094e28d8ace847700141318039122623fc48a822b8562092c114c1a50b5907fe5168959087e28ca0d8c825113a22541a482f1065105be28d827b02c209dc591413d8a020444184413b911621d44018883110e206c58580bb95fe0f62001c0bb0006188a074c46b036102ee00181f3017603a409e849b02de04ea09ec43b10a504ee4298123140e2824178850f06920f7c4a540e98066012c074800303e602ec0ff8033045204ec09e80710ffa106c41f413b90ba11ac1c4883f026604ea114c12300661d4c321413d86ea0ecc12f8617027907fe00188570246045e1f9885681d3000c05d80e90066045c22c846b03fe085c0d8c1b110b9085e01d8421098507fe0ed807109a608a43fe41db807623c4178809703b506c61d98616822f03a40198116830f08ec42e4117830e00ec08b8133107d061e47887fd0a1e025c0d841178076134c2878bf705c903a601982451436215c47782f1012e048c1478021168e156a001c117000603a402480470936199c439816f86ea050604c830301462b343b6802d04da085c5674117800603a408b88ff096210ec43341178046126c001c51f000600cc0a98003006603a405d81cb08e60dd41a78116827b0d3c36d40038006147a071c0330095000e01980bb0282000c4018845083601c41d9888b08b60fbc09e84ce800704a401c88df00060ecc48d845b07de04f445a400380720e3c0388287030e2a5c59185b50b5a16042dc825300062e0c071816f03fe2fda09dc39902750506019812907322c041158141122d08ae5808399025200e44438141828211b434940e981d208ac2904241809215da115c03301d22ca2110c34f1699085602c869c827b0ad42d840e981d211cc09e80bb042a011c4348865048e2dd210ac0e908e602ec0198047044103a609e80bb042a00cc0748803110621d4114c28f001a0fc432f40e9842a00cc09780e8842b04f405d8867147628dc0978ad513f504f605d813d08e6011c10a803304430c4424e4215808e01243338b9b093504ee09d8692827b02ec094813d006603a4422880309a60e3c14782f10f62222c1d9888708da06ce07a802a81d300e446f838f01d104f6433849b173610ea08bc117027a1a420d8c66b15a21a220d1ca5d029e25c20c3c2c312190146048805082db00e44894129825204bc42240df85720c5c58540bf807623ca05dc0bb017e037a09cc2b106b62f5c04a89e681c317a4203820a81bf216c01d866e817f02ec023804110d600cc40340658e0e019205dca3d0066085203fc139084d013e02780450076002446a404f907600fc3a7401f809e007c012807f136a22140218a1c80ff013c00f807f008a012442d407f804a) (q (ReplayFast.packedGroup 6 0x227206fc04700a101661708051026e01440018453008e01045b9805901be114c1d984871002072c13f8361020d016602080470006114c02c800501bf0ff45dc40599012114c02c8b2881870d840f7405b83422adc4f7405180b6014451d886701be2cb41008a3d05e2030c00282331485030e001895d08a6290409780c281bf014417040c38376037a028c00300b614ec05f8245018600cc596800500a2220c442888b05e20a2a028cb2d000a00bc05184530b5604540288a5b0bfe25ba072ca830c4d01460288a5f13d2036e292821080a304541a582f1062601444ba40c38186200c441800300b6114c42280e506ba0ac4002888b0292220c11381250a1602340a785eb0bce166c2d285a102e6036c12440e5908a000c22988890a0e04a45fb40c38676030a05fc499000a125a02dc05b10ce28ec05f8b2d024e28f205fc2e100b7000c05f805b00661234530833b1119016e05f805b111a000c229888305621234444848711160fbc0c9405b817e000c02d816d01ca2ca207ac00308a62ca4132803907de286446f40bf8006114c0b78033165a001405f8883110e22144458347051a0bc442280f5071a2c340eb83d30b5a21d41d085c3052e14bc198825c817f04540198005017e2fcc12585b50b26051c200813b0ee105be0d18208827717fc4a0405b891a081a007c0f90072246c48681d7122d000e00780030a760094068813b001e000c0128b2d00b600140b7885310b221841fe82a482df04ec0078003004a2cb402d800502de118c09e416f8006003c0128b2d0936016c001800f004a04ec596800505462ee4141813c82b7046c0d34159977220120a7c08d151504f618388f88277016c5038857036e286a02dc00f00b6000c012853b01a30dc404c80a70f3e034c06881e3041d016e02d8047000611ec0078025165a001424d83fd029d016e0078003004a2cb424d82bb017e016c401815911bd016e002826508ca016a09bc04709a5045e339860704d207a205cc2850502201a008c2850951003e08b86230172000c23781170ab204dc42989c9007623ac596866f0276028c50280130ba2175c2e7858d0c2a16e42e183cf001e004409e83ef016b02d429e8702827b23ac3dd87b90f6a1564508815b038a083209dc28106ce27240a88a0c826f02e4001846f022e0c0409b87fd107e0d9c1428b4c826f0c0405c800308de045c09b83c10076236409a8367167604b410b8070826f11bc580824d0b6a16841a085d3007623645cf8756825b09fc5a64117822e02e41ed851f022f02e4001812d092a045c24d84130c3e21c2096c0b9025a0c04001847b008e01042848bf70ff5045e02380b98172215c51081230172045c50340df8126141c3138be10ac209a45c240bf8376169a05cc0b90a3e290205cc0bf017204bc001847101be23fc4ae81370c3e290a06fc509060222d404886f8817f000c2388227025a142401c80bf1036037c074c39f1109037e43384710b2e221c06f88750766222c2048525082d037e161816e817f14ec27588830d920d7437f8aa7011a198205cc63f100501661c480de803716e419283e7085d000e00d8003165a072c09d800306e6006c05c8199000a2cb424d80bf00b203a442e875104c60dcc42c835b05620aec375405980062cb409d80bf0036126c05c800500e20e7c4308b2d0ffa0dcc42c835b0562205415d8bd70dd616b42dc83250872016434d40bf8036000c596813b017d031e08f80c6817f02fc24d413b80060dcc05c800500362cb4023804109360ff440684671772098c24e40e98526136c1b9813a8173000c5968b29027a076c00d8003165a1ff4142864303e60dcc2ac8853056a06c414980e91772127417e867709c2218405c825f1402096436a82c7058a0edc15e8519039102e605c885c8363006c5eb85ad0b72000c59687fd050a07cc1b98071064a10bc1d082c10672185c5dc81b083b7000c596813d0c86126c5eb85b70aca07560918be8827b000c596801b008e04f40d8c39f093904f60018b2d1652006c0018b2d03960c2c15d801b08e6000c59683730082126c121835b0dd5006e00d80ff140d04ee12f8a0103aa096207fc8571636253a00dc0030362223409e81db000606c4446813d1106219c158801b05760a4c1b9872b0e4e2cb418280a7173209ac33b833f058e149c09d888704be03fc30e825907d60ec4271413b800a222c401814908c2085200dc88310ce0ac41b9800511162cb440181490e561c9c43a881b057604ec5eb85ad060a029c2b385b904de0c9421783a105822ad419e8527055a187421285430a8203541eb801b07c506c609e8003165a06c410381db84f60dc412941d5858e0b141d883b70462144413a41bb85660ac44ae41b180062cb424d81a3867605b20c2c2910512243209ec13d10ae2884091894f17d2157c2d08bd7140d04f6001813d030a22320c9c5b1108906162708185073e220a0c2c81b111622241d486050b422f5c433416f830a219a09ec003165a2ca40018039165a04bc17a88fe81cb025c09789568187220c0b68a1a80d3254c4ac8955010a2532028c96f12ba2504146824506f100b641288a3112a0d3c159847901c900a61a780c28007000c0028029005a01440f9855910c21c6c03480a910b101a642d8853102a08a45eb4051805a00a4001800500d2) (ReplayFast.packedGroup 6 0x1d320b6c49310e502ee0b78846802b0f041cc81dd165a000c0b680bb071605c400a81cf03361ab20b8c95f12f622dc0e3896882df21a444a8805038e21da05dc9db13ee14cc05d89e482db0e7c0ee40bb81762e420a7c13f029d05a62458b5e82c320dc3fc846b0021057e13f815d02be2244452846f0951057e13f846b02a209fc254884682bb0d6c3b3414f891608e4294837309810526235846f1149051e411846b104105160d0846b1099050628d83750635012e001804a827b00ec03d88a482770e7c062412f82ea210c43d8819100204bc0cd814d026e03640c7858f078e0be2097c12f100104de16d8b7d0cf904be16d884282530d6c1b48832824b0bc4070c35b056209141c780e11771048e1b68932820f066c043862481ff0014403848f003e203c28d834f014503e61b8887f0156220207ac371109e02ac42840e78232060a06fc1a51131035604c8371014e057420182fb01a503461a788730a36028a062c34f113102fe5718848816b029c3cf40a384720dd42a5854f1612074c0d5408988a6022422f82348113007c4524085912a117c4484071869e226a034c34f14e5018e22f8b5707b101860f284fd011100c62f2817a805f16742c7400f95020352001c00f00c6281c0188b2d00c200145088a0b000600bc2298853043201a4051848d140a07cc06289270bae18540924069801e018c5038031165a08640308005142228340d485d10aba27242e2894a80c700c45cd806300c20014007800300d212340f980bf001e000c030848d03e600c459687c3000a114c1b382a10ba2175c2e7855d0c2a170c0738953129a256406280b480d3018c030800500622cb4007806910ba216c430808510a901a6030800500c600c4596800f00d2000c2298091165a1fcc51886ed139d01860188301001e283c4298123140e2cb4011866f0006114c16e85d10aba2fa44a54031893600c4007800300c2001424681f300c601c405fc861180a2052038c063001e000c0188061091a07cc002803b027a30144584063801e03fa030c00f0062000c030806311ee048c01d87531161018e42f883f08a604cc5fb8b3b0a12218424381ca80c3000c007803108a6215c510812300c207cc2848bf7139501860078a210006114c2438a2307de2bac25d89ca808302440de4031801e010401888528083000c05f806104ce0104007803100c200141fe88590006114c0b8881480c30104018800f10be21742d1883e80a3073c35640418062003c42b40318936003c0188187007623641c680d900c6190a018c00f143e272c06c838d00c6253a016cbd7155e2fba015c25904b60ffc18e400f801e2e6c170800f005a000c018802b00a22e3c001803100a2114c030807104be0ff4020880d07ea051c3cc84010aae202c2c683a1091a183c12c880f0e060a4c4034041800600c4020805080e32e3c02080ad1011018600283b3171e010440485a31015014622988451006036408981451112001444582910c5a155c2c783a10afe2a24443825f091a096414980708063000c0178b2d00662c4c05182970a5e001413d81bf017e057c1ba851b04ba0b2c15582a7063500ae023800f005a000c0178115005600cc05182970a5e001413d80bf02be0dd428d825d05560582015c02d000600ac07a8031091a081c07c800308a609942cc83f5007210042c6860f0e060182018c11501f20364132803908022ea448b402b8006114c00280f9005623da007c00f01be0b82007c00f0006114c0188051165a00cc002848d0b5601c406180d107ea051c3af87030e0a004a068c107104901c642288851116036c44640518062003c001805100e2001424680410ff6203c187880c80e30104594805b82ee1fea028c031005a000c2298803108a051416788888063003c02d8047006600145968003091a16ac2298115006227cc4f889eb128214945eb8bb50c1500c606c8b2d0b5601440388031080218244b7407197d225d2028c5630abe164c2d08a8d00a100c60a384010b1e0b542d08525006100ae3d2838f02d200aa02dc047001e00b4001845300b6099407c818501ea12341038039066e1494030c0d11229016e2298005090e09dc01c8b2911be1e94284838f02d21762007c02d000602fc1ba800f02820b82007c02d000602fc1ba8453001e016c030807100820014404880b024f168c3fd4061908a21d4443817703ae2224002888a801f00b400180bf06ea114c007805b84c600ca007c047001e001448c805b160206cc0304125885a1c0a083c7f31139037e258802c8187227c3f9882680e3010403887fb1012075c4064059978e0072028cbd712e900c65eb8976805b01440168031008e21a2018c059173600b402c802300a2000c01880470eaa219417880c3000a123443882d110e5030e12380230eaa0bc41a4800302fe187c0e18870806300b402c802300a2000c01880df0eaa21c4432808510d900c60118453000a0a7413e817f0062111c13c82ef008e1d54432886d0502091c1e48b4a805b016459680510006114c0168047103a1fcc447402d80b22e6c02c8b2d0066001402880df0006114c016848d0406030c083812506ee0aec3f982b108ae209a092c30d113d041e44e882513f219aa016c059165a00cc002805101be08fc0018453005a07043f98821010a2062016c23f005a)))) (q (q (ReplayFast.packedGroup 6 0x984142802300da0144031812e80a3073c0088005109e2094451838d0336014407e867e80db01b4031817480db0044002863c80c709840e78371050a01b403186ab0342066c410406d853604ea02dc011000a21c4432829b10d90046008805b060201b40b38003048101b6036804500da016c1808011007e202a036c07100b60c0445e807100da004441c8011109a02cc449882300b60ac412585b31532176c008819b02720254127850b00ba226c454806b014e0dcc31840b380222134411805b00220c04405873d03322f5c2da85ad0b0216e41cf889b0f5a21f40158055114101b603680718022000c4ce406d80da004402d830100e20a1440540719772016a036c05b0602004440580111126016c142801100da19b4150406d802220e41b3801100e2006c454405b802221bc023801110de00ec38a40538526096411b825680670aa4206401583361aca008c011002a00cc21d80110e1a0052019c0270005005600a8047002100560088045002200540c6803300b2014c0018009076624243b18a2b0056240202cc9910012231a029c011002a1c84001800911ca241402980030012242414a890508d61d743b0823d0b060e940a180f101ee03cc30086050c522a8c2e385c9121622cc10684df06ce01b4096405388d6000c0048135050612fc1a085d717de103416e890b1202006c481403380220054390813503ba000c00488fd00b2242402d81050066240c029846f121604fc0b44053869e03641f88135124e17442ae8aad0b1a00840fa84108067000c00483f1026a014c019846f09c2242a019c003001223f409a803280b7005400484cb07322394130846b0d0a1b7c0c0848b003a242c27683f680b3000c00488fd0e421924261845907de000c00488fd026a014c019c9270ba215740194053800600241b3890b140622cc0a180ce8067000c0048be91165005601d801180b20c0402580590602016c01f8015006607741d9883b08b201641808011016602e40704015802200cc02c83010166014c0088059060202e400a87fb024a201200ac0110066016418080b90816211c20d801480a700440198059060202cc019801100b20c0405c80530ff60d3c5a6846f17e2203a029c033020a004402c8301017202d4229845908de03240298813104a106c1d9881880a7059c0c68bd70b5a16e43d6802b020a014c44040b58fe6088440940b3817220d44248a970b6a16842c985d317de227c5018143017d0166019801110d60164416816f01f20166059805910d20bc400180090ffe0a0422c88710766219412382b70f5902ce420805910d20bc400180090ffe0a041e18865076621c41e582bb07de040406c814d023a1734283816d0c69016600181050166016443240b3800600243ff871d0e3e0f0c229845908de21c443980990c522bcc1c980d680b3000c38e871f0057097c5748073020a026402c802b17820edc1da403380660f141808011017202cc05a8069018a16842e982a108d605140928890818b2a5c12482b1108d02d60598033078a0e641808011017202d42358149028a0314404803f106e0dd40a382b503361ba42f686b681c30d3c5a68828816b0d3c5e582a0816700cc00888990b462122032c167000602ca019c01110d621b41a7828102a22102008c01100ca00cc001815280cb000c03280b3809220b2032c06515b623aa032c003007e2642030c06f00c900c6159817c802b21dc1d980f48023038c00a84e90012143c0088129006201841d984a308d605840478121022d01860ee82b1009f05ec3a385e680630024287804f07fa1164018829300c202d4500406189460e240598a6a8063077415085d1056200c200ac0e30022038400a83b300c204fc0a783c5073213ac28781210d2901860918890802b005407082990022038c13e8127020a122457980610912041409f81690316040c0ae84eb0a1e04ca064c4a1095a0e74064413381de0aec0cf86ef0d1e03340f8412784c2004407080e3027e053c0af8175078a1142070c01101c6038407ac895177a211a00ac0bd02ce0052070c00907fa2ee422c884f0a1e04cc0708269081d0046071800903be21a4008887100121ffc14284a908de1384439401190d2116400480110ffd038e07a80e282470fc409084d081eb03d41cf812301f20ecc00484a302e200fc09341718b4620a2091c0f900120c2c0ee84f703ba0024193803f02ae09fc54b85ad0b4216e42e981230bea1d6c16082510e6e2bda01ac049006903d61cf80f502e5038e1cf80e3073e05c20b9c0e302e320b40b7c15300921882096c22307a103e600481de81eb00241cf804f073e077c340803f177a1fea05ac2c1014a077c3408369178502ae1b487e5124d00b61b880a70c0602d200dc23906e22d8200ac18d03ba2cb400a845308b211ac23780f5005a21a44028877108e225c54b8373003500b614c846f08d611642298b2d00060dc4016812d01f202ac439880f152e16b42dc842f058209aa096c003029e052207ac00310e2228c4278bf1115500560ee8015073e211c07a8b2d000621a4448880510ee12240968a9702ba0d1400dc01b0b5903d61cf85a307160e94302857f0cfa257a016c00308622cb40d0881310821fec2448285005a03d200ac1dd002a0e7c0018869112a224443b8847025a2cec082815d0222) (ReplayFast.packedGroup 6 0x84c501401d80020094141801b00261fe4019846300a2203a000c02500aa0004025801300361fec08280bd0052097c00e806b020e0292014c013100e20041c087f68003012c009870900aa009400d81990002055c12f805300510006012801300221fec02a827b050601cc231880f0a360dfc5a982af0106092c08c85b50b5a164c2dc819704aa000459f87f680e70094009805501561fda02ac01300aa01a600187f880ab006c00980110ff2015407f40598026000c4624055802209ec00980d50ff1006e00d805500b20024022800300220014023899e80b3006c02a80130022001448488e7072e22fa02ac05500360164032c0490012000c00880051075016602a800900360044002886080ab006c01fc01300220014406402580261ffa00dc01b008e006c024802480770ac44024025804a006c0b38003106e02b441440258036011c032801b8036011401d80250036217403c883e80770094102801a804b006c0128013099600241b481a90ba216bc58680450ff50096004801b002601143ff401b8036000c4cd800312fe004c0018059118a07741c68b13028620ac08d807c8037009400d80130996117c0048283002600cc5dc80a08067004c0ac401b8036004c00480110ff2132c22f88c3161a16842e9876505ba151432d88ce8053004c3fb8c05101d006e00d801100260024265845f163622bc58685a10ba61d9416e88c1018e22e200dc0130012132c22f87fb161a16842e9876505ba203c00d8806804b00241418013120a231c22f80290012004c48080250ffd00a6004801311b6002400988b30012004c482845f0012004c3ff806312060b742e8855d0b89009639088b30236064200bc011000a000c4cf401589222d7a009c03f0076004c00a88290022001441d882d05b6163c2d080ca802b00440028017006601a4012801510e2225444e82f10652209200ac02900aa03bc00a405580d2211c42482f10652204a014c84110d221ac01482f104be0f2c15f81cf102e0aec0cd8632804b00440348005010a009402a884f113a228c1c682f10562036434385e90c7a178a02ac02500220014042845f0342037c2d680ba806700442298017003e0014019805500ea22ac0018011003e1d1444f819900e60b6c2c785a10b7a00ac5eb87ad12d501d6008827b0006001411c8a0306ea146c56f854b043e14e425984f9057a0502039c01103321c5c054885080ab004400f8003000a03444354033802209ec00b800500f60222012c011000a21c422f886c802f00440018167000a10140318017004a213c44a873f0e820ac41ad824b0b6a160406c80330c7a209409c8095087a01dc286850b0a060bcc1c3847c8067004400280551049009600b80630046117c23180250066014444b806d85b60ac4543858e80a3000c082801108be118c012800504720dcc5018619033e029c0698083057603bc14f86c10d6219d40cd81f901ba06b440e4033889e02ea012c01100060014423885103420d6c158823906e6280c30c88130576067c09c86c103f21ac200cc0cd0d61005e008800300c6008c002884110d221c41ad845f08c621b443983731406186440b82bb0796067c3384015889e092a009c019002620b441a87f31021004e00980510022000c00a801704be123c15d80ef0da9005e1428013002a02cc03482a10ba2173c2d781950176069442340158026014400880031082005c12f848f15d20aec1e581d1002a205a00bc011000a21c40098869108200cc436401380a20044001802303320014009825f091e2ba4012807300ea005c061851b0472280c1ba854b043e14e40b280ed09660b3459a401780260044028800304be123c012886b10e60d3c1ba86da80270044002801310e2213c44e88a3002e01b4455401381460a1405c80b100da02d429280130bae0fd40a68bb0816300440018899016205340c1851b092208e41ba811103161dbc0ec40b990921fcc40940b5914a1fb458640b19132087444f40a390d60d3c008800310d6210400282ff10e6146c24880a280a30044142800500a202c4059887081630144034828500520a842e885af01de092a014c28510ca21a4014886a80a3000c0088051091e009403688810786227a036c26700210146008800500a222741e1887e80a30144036801104f60a1401180b1025e14ec0068afd027902c6061875f002e0f0c43d406d802200140d088430536213a028c011000a2104432887110d61eb408682da80330a1402882930032097c12c83a100da004400288291076053408c818e80db0a4c12f8259076e0e8426d80110332000c082848f076a08b405881890316050c10f811117ca01b405c818f016501b600880051082063c4384019803220b40088005105220ec05a883680330a14031806d0166006405c40bb961a092c1588890803300440018285057603bc12585b50b42164c2e982a102ba124436a801916be044431640b99772211a05ac14d01cd01c61c6813680a30a140ee805100da018c03880b3802200141a6407181de01c40888285049616d42d085930ba618b4150835b108d01c600182bb0022123c082874d0316040c346815d02c61bac35980cd03f61962036c011050a0014438884100c621a415483aa80c7004402dc27b01a90146008800500b60a140118051177202ec448405180b6)) (q (ReplayFast.packedGroup 6 0x1e00380010166001c04a8005015205dc02c4007801e001401e8aa9000e003e01b80010171001e007818d003200dc03e80b500de0ad45eb85b50b66164c2bc801b01460d4c04f8087167e0734060800703ce07dc36e401b80fa01bc15a8bd70b66172c00f80450532006c1388029008e00bc05786790b5214a4160806708920ba411784dd168100a6138829900de0ad42d985cb003e16b42dc83b300ca0c941d0844d02860fc402b401f89161224057802f008d006e03e8299060609e41f68bd70b66172c2d685b9056a01bc00d8065064a10bc1d082c10cf202bc1b5802f05da011c26e810507c60e0c09086f2803701141d98047005e02bc33c836f0a520b0416282e907c213742a34019806e007c0078037016a0ac41af804e801f00dc0084001801e00dc000400b8016028200ac8bd0141003e0088023005601b4028400180460004058801b00ea01ec02680588003000c000801b001e0054029400f8002003c01c804d0031009615980550ab6157c2b085b90aea2a64020806b15d2097c1cb8017014210bc16c80308033006c00780010782002c00e4001801e006c014802b00fa0acc0288105004a02d400080110576066c00c81110c5a163c2d08b0a8033123c3a681030316058c057864d06ba0062012c05d00f9003e001801b02ce0634012800f002b005402d808505622eb4125405b809a005202ac0011665013608d80e516390056040801d175a2f5a007c1a100aa014c049807100c62c2c2ff85ad0b6604442dc8a9907b22dec034805f0526015458585b315322dec02f82b3009a023402d80a7060a08e400a83730cee03ec007408d80aa19145454071917a018a020c0010de1009603e8051008e01c4008401b8036004c001821a8037006c1e0830b004a010400580848083010418580250122056a039c8bd0142027418f81d48083006c185802500730f04005806280370c2c012801b0082000c27a830b004a00e4185802505d62642020c003007225fa00dc08d06160094020801b00e602f4055401b8262006c056819d0b89006e098801b010a0e3420a824c8037026418183bf04f604c404880eb0036117406a82ff013901061858025018602fc4d4893713860ad402040bf917a26ac05f892c8187025c45e8085014202fe0488178815704c40758094812f025c01380aa811b0c2c01280531636018a017c36b073500ae015803300a201f40378011056a021c0cd802f05b501760088bb70b6a164c0fe4057810e0ad42da85b30b26176c02b805d000e042c0f5810e8057007c012c0b100560092000c001011902f6000877e817700043bc40b98002222a05ac001111102ce00089ba8163000441840af80022232056c00112e102ae0008a68815300044dc40a58002281a051c001110902860008a40813b000451e4097800228fa04ac0011349022600088fe810b00044ae4083800225d2040c00112d901f6000881a80f7000449840798002253a03bc001148501d600089b280e700044db40698002278a032c00110e9018e00089d880bf00044f5405b800227ca02cc0011305015600089e880a700044a0405180022112026c0010f5101260008856808f0004443404580021caa01fc001116900ee00088de806b000448940338002200a015c00100061cac40187270056000443a881b10ce0ad412585ad0b721eb407440258066007c000803510060a4444387250e5220c440d804d10ce15ac15a814d00b6221404c8303077e22340a5802506a2149422e85b50b5a16cc30a85dd0b86172c38184430a7e0bb413483a700be0cca01ac001100600044188857031a01342b680011112221c433838910360ad4122845507de0a44392872917ae082c2da83410aaa29ac278803506e20dd4442888d02960bdc28283d10746127a01ac00110ce206c4448bd70b6a18541f78291048a0ad4443838904160bbc4ff8111013211543958431006a22145d38bc10be605ac0a18af10e060cb4195888d07d20b9a01ac00110360264444888710ce0e245eb85b5068229ac28083ef0522091415a820b05de0c84136861508aa05345788523014e2f92019c167005300040018830804b09241c68844803f0004441401d800228ea00dc0011489005e0008a368027000400189948023219c000c013008e004c00080650026059c00180010022001401a40138026000400e801b008a005a00dc1b9003500760008011000a00740048860803b000401f40138002004c0088005013a2422000c001008a006c00f80090006007200fc04b007600a401283270022006c247801f0002004c485890107ea13ec009801b1406047c0a188db012e02ba014c0010066006c0088025064e123c00f80010026242c27d801b0022123c03a402580020114014800100660094000403b800200ce0d7801a8053000400984fb0026240c000800302ce047c39080631202025c05383050042158c2c9808102a900960238058800300940248001001200941b48029003600cc14b8a0105822f0c40a403380520004004803310b6009442a8381102900ce56d8000805300940f08000804b00040048003003600760ee825f002200143c940018026000400e80250076004c40287fb049616cc2ed808f0dca1fda00ec01300d200740008025048a0a0c00d80130022123c3fc8807100a007c178880f0ff6) (q (ReplayFast.packedGroup 3 0xa3400680af0a36123400080110602002400180b100fa01fc1c18060801b119406d40018096000401d8001006602240008357007d001e00080070066001c01a80890b1200fa003c009000613540018006801702540218010800f001c024800700160894047809b00fa0acc03782bb0c7206d432a400b8162001e003800b00860252005c12b0176255a003c1b70149000600080070106001c0008077056a02e40488077021202e2003c005000e000c0078023002a001c04b800b004e0214031800d004a0072006c0070766005c006802300e60a640164015804622f40428063004600541c580b6801f004405a817700a1) (ReplayFast.packedGroup 2 0x40048007000a0c0405280030015001e0008009000e01240528013023e022c010855f0b422f5c03c4007800e045400080090006010c04a875300f5001e0288007000202e40068adb0145003608980d9002210042c7857f1512011c2ba80010602))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20826 : (runProg 6 (evenMask 217) (s20826,get4 s20826 0) p20826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4435 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h44 h66 h68 h77 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s20826 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6892 u70 70),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1520 30),(R Z7563 u82 82),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u101 Z2738 101),Z3810⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R Z7008 u70 70),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,(R u37 Z1960 37),Z2886,Z5439⟩,⟨⟨(R u68 Z1032 68),(R Z7131 u98 98),(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u101 Z2310 101),Z3158,Z5849⟩,⟨⟨Z1240,(R (R Z7401 u82 82) u98 98),Z1240,Z1240⟩,(R u121 Z2516 121),Z3495,(R Z6222 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R (R Z6913 u70 70) u74 74),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u91 Z1598 91),(R Z7664 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2798,Z3837⟩,⟨⟨(R u77 Z751 77),(R Z7031 u70 70),(R u77 Z751 77),(R u77 Z751 77)⟩,(R (R Z2032 u36 36) u38 38),(R u121 Z2930 121),Z5583⟩,⟨⟨(R u30 (R u21 Z1104 21) 30),Z7161,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,Z2379,(R Z3210 u94 94),(R Z6066 u70 70)⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z7433,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2594,Z3575,Z6345⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R (R Z6949 u70 70) u82 82) u98 98),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1656 u94 94),(R (R Z7745 u98 98) u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2830,Z5026⟩,⟨⟨Z800,(R Z7052 u74 74),Z800,Z800⟩,Z2170,(R u121 Z2973 121),Z5718⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u94 94),(R (R (R Z7207 u74 74) u82 82) u104 104),(R (R (R Z1147 u70 70) u82 82) u94 94),(R (R (R Z1147 u70 70) u82 82) u94 94)⟩,Z2433,Z3291,(R Z6095 u70 70)⟩,⟨⟨(R u91 Z1390 91),Z7480,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2647,Z3649,(R Z6464 u104 104)⟩⟩,⟨⟨⟨(R u27 Z528 27),(R Z6980 u70 70),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z7807 u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2866,Z5188⟩,⟨⟨(R Z906 u2 2),(R Z7089 u82 82),(R Z906 u2 2),(R Z906 u2 2)⟩,(R u44 Z2239 44),Z3074,(R Z5776 u36 36)⟩,⟨⟨(R Z1197 u85 85),(R (R Z7254 u74 74) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2449,Z3376,(R Z6131 u98 98)⟩,⟨⟨(R u30 (R u21 Z1449 21) 30),(R (R Z7529 u82 82) u98 98),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,Z2690,Z3737,(R Z6614 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6897 u70 70),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z1526 30),(R Z7646 u98 98),(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2758,Z3816⟩,⟨⟨Z684,(R (R Z7013 u70 70) u104 104),Z684,Z684⟩,(R u37 Z1970 37),Z2892,(R Z5469 u36 36)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7135 u98 98),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 (R u77 Z2322 77) 101),(R u30 Z3173 30),(R Z6032 u70 70)⟩,⟨⟨(R Z1252 u72 72),(R Z7407 u82 82),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2553,Z3510,(R Z6296 u82 82)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z6932 u70 70) u82 82),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u30 Z1622 30),Z7674,(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2802,Z3866⟩,⟨⟨Z755,(R Z7035 u70 70),Z755,Z755⟩,(R u121 Z2096 121),(R u121 Z2934 121),Z5604⟩,⟨⟨Z1108,(R (R Z7188 u74 74) u82 82),Z1108,Z1108⟩,Z2383,Z3245,(R (R Z6071 u70 70) u104 104)⟩,⟨⟨(R u27 Z1368 27),(R Z7449 u98 98),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2606,Z3613,(R (R Z6372 u82 82) u104 104)⟩⟩,⟨⟨⟨(R u8 Z373 8),(R (R Z6954 u70 70) u82 82),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7757 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2853,Z5115⟩,⟨⟨Z813,Z7073,Z813,Z813⟩,(R Z2217 u108 108),(R u121 Z2977 121),Z5748⟩,⟨⟨Z1158,(R (R Z7214 u74 74) u82 82),Z1158,Z1158⟩,Z2437,Z3312,(R Z6102 u74 74)⟩,⟨⟨(R u27 Z1400 27),(R (R Z7502 u82 82) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2652,Z3666,(R (R Z6539 u98 98) u104 104)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z6995 u70 70) u98 98),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u37 Z1885 37),(R Z7812 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2870,Z5309⟩,⟨⟨(R u27 Z945 27),(R Z7094 u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 (R Z2247 u36 36) 44),(R Z3101 u108 108),Z5796⟩,⟨⟨(R u8 Z1207 8),(R Z7259 u74 74),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u44 Z2453 44),Z3384,(R Z6140 u104 104)⟩,⟨⟨(R u30 Z1504 30),(R (R Z7540 u82 82) u104 104),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2698,Z3746,(R Z6626 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z6902 u70 70) u74 74),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1584 91),(R Z7650 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2777 u38 38),Z3822⟩,⟨⟨(R u30 Z688 30),(R Z7023 u70 70),(R u30 Z688 30),(R u30 Z688 30)⟩,(R u37 Z1974 37),Z2900,Z5490⟩,⟨⟨Z1095,Z7141,Z1095,Z1095⟩,(R Z2350 u38 38),Z3186,(R (R Z6036 u70 70) u74 74)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7424 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2561,Z3522,(R Z6312 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R (R Z6938 u70 70) u104 104),(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z1642,Z7678,Z1642,Z1642⟩,Z2806,Z3891⟩,⟨⟨Z760,(R Z7041 u74 74),Z760,Z760⟩,(R u44 Z2128 44),(R u121 Z2939 121),Z5618⟩,⟨⟨(R u30 Z1112 30),(R (R Z7194 u74 74) u104 104),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2404,Z3258,(R Z6082 u70 70)⟩,⟨⟨(R u91 Z1379 91),(R Z7453 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2623,Z3635,(R Z6393 u82 82)⟩⟩,⟨⟨⟨(R Z429 u13 13),(R (R Z6958 u70 70) u82 82),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1786 u36 36),(R Z7766 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2857,Z5125⟩,⟨⟨(R Z825 u72 72),Z7078,(R Z825 u72 72),(R Z825 u72 72)⟩,(R u44 Z2224 44),(R u57 (R u27 Z3003 27) 57),(R Z5755 u36 36)⟩,⟨⟨Z1180,(R Z7232 u74 74),Z1180,Z1180⟩,(R u44 Z2441 44),Z3317,Z6110⟩,⟨⟨(R u91 Z1423 91),(R Z7508 u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2668 u36 36),Z3690,(R Z6558 u98 98)⟩⟩,⟨⟨⟨(R u44 Z581 44),(R (R Z6999 u70 70) u98 98),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u101 Z1892 101),(R Z7817 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2874,(R Z5377 u36 36)⟩,⟨⟨Z989,Z7112,Z989,Z989⟩,(R u37 Z2278 37),(R u57 Z3111 57),Z5801⟩,⟨⟨(R u8 Z1221 8),(R (R Z7268 u74 74) u104 104),(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2465,Z3403,(R Z6173 u74 74)⟩,⟨⟨(R u30 Z1508 30),(R (R Z7544 u82 82) u104 104),(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R u37 (R u21 Z2710 21) 37),Z3754,Z6678⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R (R Z6908 u70 70) u74 74),(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨(R u91 Z1591 91),Z7655,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2786,Z3828⟩,⟨⟨(R u77 Z701 77),(R Z7027 u70 70),(R u77 Z701 77),(R u77 Z701 77)⟩,(R u101 Z1998 101),(R Z2911 u104 104),Z5538⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),(R Z7149 u104 104),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,(R Z2355 u38 38),Z3196,(R Z6054 u70 70)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7429,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2590 u82 82) u98 98),Z3539,Z6333⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z6943 u70 70),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1652,(R Z7738 u98 98),Z1652,Z1652⟩,Z2813,Z4912⟩,⟨⟨Z768,(R Z7048 u74 74),Z768,Z768⟩,Z2135,(R u121 Z2943 121),Z5636⟩,⟨⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94),(R Z7199 u74 74),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94)⟩,Z2429,Z3263,(R Z6088 u70 70)⟩,⟨⟨(R u91 Z1383 91),(R Z7465 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2632,Z3642,(R Z6455 u98 98)⟩⟩,⟨⟨⟨(R Z483 u2 2),(R Z6976 u70 70),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R (R Z1814 u67 67) u97 97),Z7789,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2862,Z5161⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7083 u82 82),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u44 Z2230 44),(R u121 (R u91 Z3040 91) 121),(R Z5761 u36 36)⟩,⟨⟨Z1184,(R Z7236 u74 74),Z1184,Z1184⟩,Z2445,Z3343,Z6122⟩,⟨⟨(R u91 Z1429 91),(R (R (R Z7523 u82 82) u98 98) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2679,Z3696,(R Z6606 u104 104)⟩⟩,⟨⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R Z7004 u70 70),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2878,Z5428⟩,⟨⟨(R Z1014 u4 4),Z7116,(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u37 Z2290 37),(R u121 Z3143 121),Z5818⟩,⟨⟨Z1231,(R Z7280 u74 74),Z1231,Z1231⟩,(R (R Z2483 u104 104) u108 108),Z3472,(R (R Z6201 u74 74) u104 104)⟩,⟨⟨(R u30 Z1513 30),(R Z7557 u82 82),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R u37 (R u21 Z2720 21) 37),Z3787,(R Z6886 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6893 u70 70) u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u30 Z1521 30),(R Z7566 u82 82),(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R u101 Z2740 101),Z3811⟩,⟨⟨Z671,(R (R Z7010 u70 70) u104 104),Z671,Z671⟩,(R u37 Z1961 37),Z2887,Z5450⟩,⟨⟨Z1033,(R Z7132 u98 98),Z1033,Z1033⟩,(R u101 (R u77 Z2311 77) 101),(R u30 Z3168 30),Z5894⟩,⟨⟨(R Z1248 u72 72),(R (R Z7403 u82 82) u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2541,Z3496,(R Z6225 u74 74)⟩⟩,⟨⟨⟨Z300,(R (R Z6914 u70 70) u74 74),Z300,Z300⟩,⟨Z1606,(R Z7665 u104 104),Z1606,Z1606⟩,Z2799,Z3854⟩,⟨⟨(R u77 Z752 77),(R Z7032 u70 70),(R u77 Z752 77),(R u77 Z752 77)⟩,Z2064,(R u121 Z2931 121),Z5591⟩,⟨⟨(R u21 Z1105 21),Z7165,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2380,Z3211,(R Z6068 u70 70)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R Z7444 u98 98),(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,Z2595,Z3602,(R (R Z6364 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u8 Z367 8),(R (R Z6950 u70 70) u82 82),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R Z1658 u94 94),(R (R Z7746 u98 98) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2831,Z5029⟩,⟨⟨Z807,(R Z7068 u82 82),Z807,Z807⟩,(R u44 Z2175 44),(R u121 Z2974 121),Z5734⟩,⟨⟨Z1148,(R (R Z7210 u74 74) u82 82),Z1148,Z1148⟩,Z2434,Z3294,(R Z6096 u70 70)⟩,⟨⟨(R u91 Z1393 91),Z7483,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2648,Z3661,Z6469⟩⟩,⟨⟨⟨(R u91 Z544 91),(R Z6981 u70 70),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u37 Z1878 37),(R Z7808 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2867,Z5294⟩,⟨⟨(R Z908 u2 2),(R Z7091 u82 82),(R Z908 u2 2),(R Z908 u2 2)⟩,(R u44 Z2242 44),Z3089,(R Z5780 u36 36)⟩,⟨⟨(R Z1198 u85 85),(R (R Z7255 u74 74) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2450,Z3378,(R Z6132 u98 98)⟩,⟨⟨(R u77 Z1489 77),(R (R Z7531 u82 82) u104 104),(R u77 Z1489 77),(R u77 Z1489 77)⟩,Z2695,Z3742,(R Z6618 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z6898 u70 70),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u27 Z1559 27),(R Z7647 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2764,Z3817⟩,⟨⟨(R u30 Z685 30),(R (R Z7014 u70 70) u104 104),(R u30 Z685 30),(R u30 Z685 30)⟩,(R u37 Z1971 37),Z2894,(R Z5470 u36 36)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z7136 u98 98),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2329,(R u30 Z3174 30),(R (R Z6033 u70 70) u74 74)⟩,⟨⟨(R Z1253 u72 72),(R Z7408 u82 82),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2554,Z3517,Z6301⟩⟩,⟨⟨⟨Z346,(R Z6934 u70 70),Z346,Z346⟩,⟨Z1626,Z7675,Z1626,Z1626⟩,Z2803,Z3868⟩,⟨⟨Z757,(R Z7036 u70 70),Z757,Z757⟩,(R u121 Z2102 121),(R u121 Z2935 121),(R Z5610 u36 36)⟩,⟨⟨(R u30 Z1109 30),(R Z7190 u74 74),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2385,Z3247,(R (R Z6072 u70 70) u104 104)⟩,⟨⟨(R u27 Z1369 27),(R Z7450 u98 98),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2613,Z3620,(R Z6381 u82 82)⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),(R (R Z6955 u70 70) u82 82),(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R Z7760 u98 98),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,Z2854,(R Z5117 u36 36)⟩,⟨⟨Z816,(R Z7074 u104 104),Z816,Z816⟩,(R Z2219 u108 108),(R u121 Z2979 121),Z5749⟩,⟨⟨(R u21 Z1162 21),(R (R Z7228 u74 74) u98 98),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2438,Z3314,(R Z6103 u74 74)⟩,⟨⟨(R u27 Z1403 27),(R (R Z7504 u82 82) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2656,Z3668,(R (R Z6540 u98 98) u104 104)⟩⟩,⟨⟨⟨Z565,(R (R Z6996 u70 70) u98 98),Z565,Z565⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7813 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2871,Z5316⟩,⟨⟨(R u91 Z971 91),(R Z7108 u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 (R Z2248 u36 36) 44),(R Z3102 u108 108),Z5798⟩,⟨⟨Z1208,(R Z7264 u74 74),Z1208,Z1208⟩,(R u44 Z2454 44),Z3392,Z6153⟩,⟨⟨(R u30 Z1505 30),(R (R Z7541 u82 82) u104 104),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2699,Z3747,Z6653⟩⟩⟩,⟨⟨⟨⟨(R Z113 u4 4),(R (R (R Z6903 u70 70) u74 74) u82 82),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u91 Z1585 91),(R Z7651 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2778 u38 38),Z3823⟩,⟨⟨Z689,(R Z7024 u70 70),Z689,Z689⟩,(R u101 Z1995 101),Z2903,Z5495⟩,⟨⟨(R u21 Z1096 21),(R Z7146 u104 104),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R Z2351 u38 38),Z3187,(R Z6042 u70 70)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z7425,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2562,Z3524,(R Z6317 u104 104)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R Z6940 u70 70),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1649,Z7680,Z1649,Z1649⟩,Z2807,Z4435⟩,⟨⟨(R u77 Z761 77),(R (R Z7043 u74 74) u98 98),(R u77 Z761 77),(R u77 Z761 77)⟩,(R u44 Z2130 44),(R u121 Z2940 121),Z5621⟩,⟨⟨(R u30 Z1113 30),(R Z7196 u74 74),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2406,Z3259,(R Z6084 u70 70)⟩,⟨⟨(R u91 Z1380 91),(R Z7462 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2626,Z3637,(R Z6397 u82 82)⟩⟩,⟨⟨⟨Z471,(R (R Z6972 u70 70) u98 98),Z471,Z471⟩,⟨(R Z1787 u36 36),(R Z7770 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2859,Z5136⟩,⟨⟨(R Z827 u72 72),Z7079,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u44 Z2226 44),(R u57 (R u27 Z3014 27) 57),(R Z5756 u36 36)⟩,⟨⟨Z1181,(R Z7233 u74 74),Z1181,Z1181⟩,(R u44 Z2442 44),Z3321,(R Z6113 u82 82)⟩,⟨⟨(R u91 Z1424 91),(R Z7509 u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2670 u36 36),Z3691,(R Z6560 u98 98)⟩⟩,⟨⟨⟨(R u68 Z596 68),(R (R Z7000 u70 70) u98 98),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u101 Z1895 101),Z7836,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2875,(R Z5379 u36 36)⟩,⟨⟨Z993,Z7113,Z993,Z993⟩,(R u37 Z2281 37),(R u121 Z3132 121),Z5803⟩,⟨⟨Z1223,(R (R Z7269 u74 74) u104 104),Z1223,Z1223⟩,Z2471,Z3413,(R Z6174 u74 74)⟩,⟨⟨(R u30 Z1509 30),(R (R Z7545 u82 82) u104 104),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u37 Z2714 37),Z3756,Z6693⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R (R Z6909 u70 70) u74 74) u104 104),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u91 Z1592 91),(R Z7661 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2788,Z3832⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R Z7028 u70 70),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,(R u101 Z1999 101),(R u57 Z2925 57),Z5552⟩,⟨⟨(R u21 Z1101 21),(R Z7150 u104 104),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2376,Z3198,(R Z6056 u70 70)⟩,⟨⟨(R u30 Z1324 30),Z7430,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R (R Z2591 u82 82) u98 98),Z3550,Z6334⟩⟩,⟨⟨⟨(R u8 Z357 8),(R Z6944 u70 70),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1653 u94 94),(R (R Z7742 u98 98) u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2817,Z4983⟩,⟨⟨Z775,(R Z7049 u74 74),Z775,Z775⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R u121 Z2944 121),Z5656⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z7200 u74 74),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,Z2430,Z3264,(R Z6090 u70 70)⟩,⟨⟨(R u91 Z1384 91),(R Z7466 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2642,Z3644,(R Z6456 u98 98)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R Z6977 u70 70),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7803 u104 104),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2863,Z5162⟩,⟨⟨Z896,(R (R Z7085 u82 82) u98 98),Z896,Z896⟩,(R u44 Z2233 44),(R u121 (R u91 Z3041 91) 121),(R Z5770 u36 36)⟩,⟨⟨Z1193,(R Z7237 u74 74),Z1193,Z1193⟩,(R u44 Z2446 44),Z3372,Z6124⟩,⟨⟨(R u91 Z1430 91),(R (R Z7525 u82 82) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2685,Z3726,(R Z6608 u104 104)⟩⟩,⟨⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R Z7005 u70 70),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,(R u101 Z1939 101),Z2879,Z5430⟩,⟨⟨(R u68 Z1021 68),Z7117,(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R Z2299 u13 13),(R u121 Z3144 121),Z5819⟩,⟨⟨Z1232,(R Z7281 u74 74),Z1232,Z1232⟩,(R Z2485 u104 104),Z3488,(R (R Z6202 u74 74) u104 104)⟩,⟨⟨(R u30 Z1517 30),(R Z7559 u82 82),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u101 Z2729 101),Z3794,(R (R Z6887 u70 70) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6895 u70 70),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u30 Z1522 30),(R Z7643 u98 98),(R u30 Z1522 30),(R u30 Z1522 30)⟩,Z2753,Z3813⟩,⟨⟨Z682,(R (R Z7011 u70 70) u104 104),Z682,Z682⟩,(R u37 Z1962 37),Z2889,(R Z5467 u36 36)⟩,⟨⟨(R u68 Z1034 68),(R Z7133 u98 98),(R u68 Z1034 68),(R u68 Z1034 68)⟩,(R u101 (R u77 Z2317 77) 101),Z3169,(R Z5922 u104 104)⟩,⟨⟨(R Z1250 u72 72),(R Z7405 u82 82),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2548,Z3508,(R Z6293 u82 82)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z6915 u70 70) u74 74),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u30 Z1620 30),(R Z7666 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2800,Z3859⟩,⟨⟨(R u77 Z753 77),(R Z7033 u70 70),(R u77 Z753 77),(R u77 Z753 77)⟩,(R u57 Z2080 57),(R u121 Z2932 121),Z5596⟩,⟨⟨(R u30 Z1106 30),Z7167,(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2381,Z3219,(R (R Z6069 u70 70) u104 104)⟩,⟨⟨(R u27 Z1362 27),(R (R Z7445 u98 98) u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2600,Z3603,(R (R Z6369 u82 82) u104 104)⟩⟩,⟨⟨⟨(R u8 Z368 8),(R (R (R Z6951 u70 70) u82 82) u104 104),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7747 u98 98) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2832,Z5033⟩,⟨⟨Z809,Z7070,Z809,Z809⟩,Z2207,(R u121 Z2975 121),Z5736⟩,⟨⟨(R u21 Z1151 21),(R (R Z7211 u74 74) u82 82),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2435,Z3303,(R Z6100 u70 70)⟩,⟨⟨Z1394,Z7484,Z1394,Z1394⟩,Z2649,Z3663,(R (R Z6537 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z6992 u70 70) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u37 Z1879 37),(R Z7810 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2868,Z5297⟩,⟨⟨(R Z909 u2 2),(R Z7092 u82 82),(R Z909 u2 2),(R Z909 u2 2)⟩,(R u44 (R Z2244 u36 36) 44),Z3096,Z5789⟩,⟨⟨(R Z1200 u85 85),(R (R Z7256 u74 74) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2451,Z3380,(R Z6137 u104 104)⟩,⟨⟨(R (R Z1495 u85 85) u94 94),(R Z7533 u82 82),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,Z2696,Z3743,(R Z6621 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z6899 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1564 27),(R Z7648 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2774 u38 38),Z3818⟩,⟨⟨Z686,(R (R Z7015 u70 70) u104 104),Z686,Z686⟩,(R u37 Z1972 37),Z2896,Z5477⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z7137 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2330,(R u30 Z3177 30),(R (R Z6034 u70 70) u74 74)⟩,⟨⟨Z1254,(R Z7409 u82 82),Z1254,Z1254⟩,Z2557,Z3519,Z6302⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R (R Z6936 u70 70) u98 98),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1640,Z7676,Z1640,Z1640⟩,Z2804,Z3875⟩,⟨⟨Z758,(R Z7038 u74 74),Z758,Z758⟩,(R (R Z2112 u73 73) u97 97),(R u121 Z2936 121),(R Z5611 u36 36)⟩,⟨⟨(R u30 Z1110 30),(R (R Z7192 u74 74) u98 98),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2394,Z3251,(R Z6077 u70 70)⟩,⟨⟨(R u27 Z1377 27),(R Z7451 u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2616,Z3632,(R Z6386 u82 82)⟩⟩,⟨⟨⟨(R u8 (R Z379 u4 4) 8),(R (R Z6956 u70 70) u82 82),(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z7761 u98 98),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,Z2855,Z5118⟩,⟨⟨Z819,Z7076,Z819,Z819⟩,(R Z2220 u108 108),(R u121 Z2981 121),(R Z5753 u36 36)⟩,⟨⟨(R u21 Z1164 21),(R Z7229 u74 74),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2439,Z3315,(R Z6104 u74 74)⟩,⟨⟨(R u91 Z1421 91),(R Z7506 u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2660,Z3670,(R Z6548 u98 98)⟩⟩,⟨⟨⟨(R u44 Z569 44),(R (R Z6997 u70 70) u98 98),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u101 Z1889 101),(R Z7814 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2872,Z5320⟩,⟨⟨(R u91 Z980 91),Z7109,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 (R Z2249 u36 36) 44),(R Z3103 u108 108),Z5799⟩,⟨⟨(R u8 Z1217 8),(R (R Z7266 u74 74) u104 104),(R u8 Z1217 8),(R u8 Z1217 8)⟩,Z2455,Z3394,Z6161⟩,⟨⟨(R u30 Z1506 30),(R (R Z7542 u82 82) u104 104),(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2700,Z3750,Z6665⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),(R (R Z6905 u70 70) u74 74),(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨(R u91 Z1586 91),(R Z7652 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2779 u38 38),Z3824⟩,⟨⟨(R u30 Z690 30),(R Z7025 u70 70),(R u30 Z690 30),(R u30 Z690 30)⟩,(R u101 Z1996 101),(R Z2906 u104 104),Z5497⟩,⟨⟨(R u21 Z1098 21),(R Z7147 u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R Z2353 u38 38),Z3192,(R Z6044 u70 70)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z7426 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2568,Z3525,(R Z6318 u104 104)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6941 u70 70),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1650,Z7681,Z1650,Z1650⟩,Z2808,Z4607⟩,⟨⟨(R u77 Z764 77),(R (R Z7045 u74 74) u104 104),(R u77 Z764 77),(R u77 Z764 77)⟩,(R u44 Z2132 44),(R u121 Z2941 121),Z5628⟩,⟨⟨Z1114,(R Z7197 u74 74),Z1114,Z1114⟩,Z2407,Z3260,(R Z6085 u70 70)⟩,⟨⟨(R u91 Z1381 91),(R Z7463 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2627,Z3639,(R Z6453 u98 98)⟩⟩,⟨⟨⟨(R Z480 u2 2),(R Z6973 u70 70),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R Z1788 u36 36),(R Z7771 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2860,Z5139⟩,⟨⟨(R Z828 u72 72),Z7080,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u44 Z2227 44),(R u121 (R u91 Z3029 91) 121),(R Z5757 u36 36)⟩,⟨⟨Z1182,(R Z7234 u74 74),Z1182,Z1182⟩,Z2443,Z3326,(R Z6114 u82 82)⟩,⟨⟨(R u91 Z1426 91),(R Z7510 u82 82),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2673 u36 36),Z3692,Z6590⟩⟩,⟨⟨⟨(R u68 Z608 68),(R (R Z7001 u70 70) u104 104),(R u68 Z608 68),(R u68 Z608 68)⟩,(R u101 Z1896 101),Z2876,Z5383⟩,⟨⟨Z1002,Z7114,Z1002,Z1002⟩,(R u37 Z2284 37),(R u121 Z3138 121),Z5812⟩,⟨⟨Z1228,(R (R Z7270 u74 74) u104 104),Z1228,Z1228⟩,Z2477,Z3415,(R Z6185 u74 74)⟩,⟨⟨(R u30 Z1510 30),(R Z7553 u82 82),(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u37 (R u21 Z2716 21) 37),Z3776,Z6697⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R Z6911 u70 70) u74 74),(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,⟨(R u91 Z1596 91),(R Z7662 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2792,Z3833⟩,⟨⟨Z724,(R Z7029 u70 70),Z724,Z724⟩,(R u101 Z2000 101),(R u57 Z2928 57),Z5555⟩,⟨⟨(R u21 Z1102 21),(R Z7151 u104 104),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2377,Z3201,(R (R Z6062 u70 70) u98 98)⟩,⟨⟨(R u30 Z1325 30),Z7431,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R (R Z2592 u82 82) u98 98),Z3572,Z6336⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z6945 u70 70),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1654 u94 94),(R (R Z7743 u98 98) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2827,Z5021⟩,⟨⟨Z777,(R Z7050 u74 74),Z777,Z777⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R u121 Z2945 121),Z5659⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R Z7203 u74 74) u82 82),(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,Z2431,Z3265,(R Z6092 u70 70)⟩,⟨⟨(R u91 Z1387 91),(R Z7467 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2645,Z3645,(R Z6461 u104 104)⟩⟩,⟨⟨⟨(R Z485 u2 2),(R Z6978 u70 70),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7804 u104 104),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2864,Z5165⟩,⟨⟨Z898,(R Z7086 u82 82),Z898,Z898⟩,(R u44 Z2235 44),Z3052,(R Z5774 u36 36)⟩,⟨⟨Z1194,(R (R (R Z7249 u74 74) u98 98) u104 104),Z1194,Z1194⟩,(R u44 Z2447 44),Z3373,(R Z6129 u98 98)⟩,⟨⟨Z1446,(R (R Z7527 u82 82) u98 98),Z1446,Z1446⟩,Z2687,Z3727,(R Z6609 u104 104)⟩⟩,⟨⟨⟨(R u77 (R Z668 u69 69) 77),(R Z7006 u70 70),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,(R (R (R Z1957 u70 70) u98 98) u104 104),Z2881,Z5431⟩,⟨⟨Z1022,(R Z7128 u98 98),Z1022,Z1022⟩,(R u101 Z2304 101),(R u121 Z3149 121),Z5820⟩,⟨⟨Z1234,(R Z7287 u74 74),Z1234,Z1234⟩,(R (R Z2486 u104 104) u108 108),Z3489,(R (R Z6204 u74 74) u104 104)⟩,⟨⟨(R u30 Z1518 30),(R Z7560 u82 82),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u101 Z2732 101),Z3795,(R Z6889 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6896 u70 70),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1525 30),(R (R Z7644 u98 98) u104 104),(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2755,Z3814⟩,⟨⟨(R u30 Z683 30),(R (R Z7012 u70 70) u104 104),(R u30 Z683 30),(R u30 Z683 30)⟩,(R u37 Z1969 37),Z2890,(R Z5468 u36 36)⟩,⟨⟨(R u68 Z1035 68),(R Z7134 u98 98),(R u68 Z1035 68),(R u68 Z1035 68)⟩,(R u101 (R u77 Z2320 77) 101),Z3172,(R Z6030 u70 70)⟩,⟨⟨(R Z1251 u72 72),(R Z7406 u82 82),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2551,Z3509,(R Z6294 u82 82)⟩⟩,⟨⟨⟨(R u8 Z310 8),(R (R Z6916 u70 70) u74 74),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u30 Z1621 30),Z7673,(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2801,Z3861⟩,⟨⟨(R u77 Z754 77),(R Z7034 u70 70),(R u77 Z754 77),(R u77 Z754 77)⟩,(R u121 Z2093 121),(R u121 Z2933 121),Z5601⟩,⟨⟨Z1107,Z7168,Z1107,Z1107⟩,Z2382,Z3240,(R (R Z6070 u70 70) u104 104)⟩,⟨⟨(R u27 Z1367 27),(R Z7448 u98 98),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2601,Z3604,(R (R Z6370 u82 82) u104 104)⟩⟩,⟨⟨⟨(R u8 Z369 8),(R (R Z6953 u70 70) u82 82),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7756 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2836,Z5039⟩,⟨⟨Z810,(R Z7072 u98 98),Z810,Z810⟩,Z2214,(R u121 Z2976 121),Z5737⟩,⟨⟨(R u21 Z1152 21),(R (R Z7213 u74 74) u82 82),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u44 Z2436 44),Z3311,(R Z6101 u74 74)⟩,⟨⟨(R u27 Z1396 27),Z7486,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2651,Z3665,(R (R Z6538 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R (R Z6993 u70 70) u98 98) u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u37 Z1880 37),(R Z7811 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2869,Z5308⟩,⟨⟨(R u27 Z941 27),(R Z7093 u82 82),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u44 (R Z2245 u36 36) 44),Z3100,Z5793⟩,⟨⟨Z1201,(R (R Z7257 u74 74) u104 104),Z1201,Z1201⟩,(R u44 Z2452 44),Z3382,(R Z6138 u104 104)⟩,⟨⟨(R u30 Z1501 30),(R Z7535 u82 82),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2697,Z3745,(R Z6622 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z6900 u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1580 91),(R Z7649 u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2776 u38 38),Z3820⟩,⟨⟨(R u30 Z687 30),(R Z7022 u70 70),(R u30 Z687 30),(R u30 Z687 30)⟩,(R u37 Z1973 37),Z2898,Z5479⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z7139,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2339,(R u30 Z3178 30),(R (R Z6035 u70 70) u74 74)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7410 u82 82),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2560,Z3521,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R Z6937 u70 70),(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z1641,Z7677,Z1641,Z1641⟩,Z2805,Z3881⟩,⟨⟨Z759,(R (R Z7039 u74 74) u82 82),Z759,Z759⟩,Z2117,(R u121 Z2938 121),(R Z5613 u36 36)⟩,⟨⟨Z1111,(R Z7193 u74 74),Z1111,Z1111⟩,Z2403,Z3257,(R Z6078 u70 70)⟩,⟨⟨(R u91 Z1378 91),(R Z7452 u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2621,Z3633,(R Z6388 u82 82)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z6957 u70 70) u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1765,(R Z7762 u98 98),Z1765,Z1765⟩,Z2856,Z5119⟩,⟨⟨(R Z824 u72 72),Z7077,(R Z824 u72 72),(R Z824 u72 72)⟩,(R Z2221 u108 108),(R u121 Z2982 121),(R Z5754 u36 36)⟩,⟨⟨Z1173,(R (R Z7230 u74 74) u104 104),Z1173,Z1173⟩,(R u44 Z2440 44),Z3316,Z6109⟩,⟨⟨(R u91 Z1422 91),(R Z7507 u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2662,Z3689,(R Z6552 u98 98)⟩⟩,⟨⟨⟨(R u44 Z578 44),(R (R Z6998 u70 70) u98 98),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u101 Z1891 101),(R Z7815 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2873,(R Z5376 u36 36)⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7110 u104 104),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z2276,Z3105,Z5800⟩,⟨⟨(R u8 Z1220 8),(R (R Z7267 u74 74) u104 104),(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2464,Z3399,Z6165⟩,⟨⟨(R u30 Z1507 30),(R (R Z7543 u82 82) u104 104),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u37 Z2703 37),Z3752,Z6673⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),(R (R (R Z6907 u70 70) u74 74) u98 98),(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨(R u91 Z1590 91),Z7654,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2781,Z3825⟩,⟨⟨(R u30 Z691 30),(R Z7026 u70 70),(R u30 Z691 30),(R u30 Z691 30)⟩,(R u101 Z1997 101),(R Z2910 u104 104),Z5505⟩,⟨⟨(R u21 Z1099 21),(R Z7148 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R Z2354 u38 38),Z3195,(R (R Z6048 u70 70) u82 82)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7428,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2578,Z3536,Z6325⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z6942 u70 70),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1651,(R (R Z7733 u98 98) u104 104),Z1651,Z1651⟩,Z2811,Z4719⟩,⟨⟨(R u77 Z765 77),(R Z7047 u74 74),(R u77 Z765 77),(R u77 Z765 77)⟩,(R u44 Z2133 44),(R u121 Z2942 121),Z5632⟩,⟨⟨(R u30 Z1115 30),(R Z7198 u74 74),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2421,Z3262,(R Z6086 u70 70)⟩,⟨⟨(R u91 Z1382 91),(R Z7464 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2630,Z3641,(R Z6454 u98 98)⟩⟩,⟨⟨⟨(R Z481 u2 2),(R (R Z6974 u70 70) u104 104),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7774 u104 104),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2861,(R Z5153 u36 36)⟩,⟨⟨(R Z829 u72 72),Z7081,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u44 Z2229 44),(R u121 (R u91 Z3038 91) 121),(R Z5758 u36 36)⟩,⟨⟨Z1183,(R Z7235 u74 74),Z1183,Z1183⟩,Z2444,Z3341,Z6121⟩,⟨⟨(R u91 Z1427 91),(R (R Z7522 u82 82) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2676,Z3694,(R Z6605 u104 104)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),(R Z7003 u70 70),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R u101 Z1901 101),Z2877,Z5390⟩,⟨⟨Z1004,Z7115,Z1004,Z1004⟩,(R u37 Z2287 37),(R u121 Z3142 121),Z5817⟩,⟨⟨Z1229,(R (R Z7271 u74 74) u104 104),Z1229,Z1229⟩,(R (R Z2482 u104 104) u108 108),Z3417,(R (R Z6196 u74 74) u98 98)⟩,⟨⟨(R u30 Z1511 30),(R Z7555 u82 82),(R u30 Z1511 30),(R u30 Z1511 30)⟩,(R u37 (R u21 Z2719 21) 37),Z3786,(R (R Z6884 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z261 8),(R (R Z6912 u70 70) u74 74),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u91 Z1597 91),(R Z7663 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2797,Z3835⟩,⟨⟨Z733,(R Z7030 u70 70),Z733,Z733⟩,(R u8 Z2031 8),(R u57 Z2929 57),Z5582⟩,⟨⟨(R u30 (R u21 Z1103 21) 30),Z7158,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,Z2378,(R Z3208 u94 94),(R (R Z6064 u70 70) u98 98)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u94 94),Z7432,(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,(R (R Z2593 u82 82) u98 98),Z3574,Z6341⟩⟩,⟨⟨⟨(R u8 Z362 8),(R (R Z6947 u70 70) u82 82),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1655 u94 94),(R (R Z7744 u98 98) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2829,Z5022⟩,⟨⟨(R u8 Z785 8),(R Z7051 u74 74),(R u8 Z785 8),(R u8 Z785 8)⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),(R u57 Z2948 57),Z5691⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94),(R (R (R Z7205 u74 74) u82 82) u98 98),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94)⟩,Z2432,Z3289,(R Z6093 u70 70)⟩,⟨⟨(R u91 Z1388 91),Z7477,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2646,Z3647,(R Z6462 u104 104)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R Z6979 u70 70),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u68 Z1854 68),(R Z7806 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2865,Z5171⟩,⟨⟨(R Z904 u2 2),(R (R Z7087 u82 82) u104 104),(R Z904 u2 2),(R Z904 u2 2)⟩,(R u44 Z2236 44),(R u44 Z3069 44),(R Z5775 u36 36)⟩,⟨⟨(R Z1196 u85 85),(R (R Z7251 u74 74) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u44 Z2448 44),Z3375,(R Z6130 u98 98)⟩,⟨⟨Z1447,(R (R Z7528 u82 82) u98 98),Z1447,Z1447⟩,Z2688,Z3729,(R Z6613 u104 104)⟩⟩,⟨⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R Z7007 u70 70),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,(R u37 Z1959 37),Z2882,(R Z5433 u36 36)⟩,⟨⟨(R u68 Z1025 68),(R (R Z7129 u98 98) u104 104),(R u68 Z1025 68),(R u68 Z1025 68)⟩,(R u101 Z2307 101),(R u121 Z3150 121),Z5848⟩,⟨⟨Z1236,(R Z7399 u82 82),Z1236,Z1236⟩,(R u57 Z2490 57),Z3491,(R Z6209 u74 74)⟩,⟨⟨(R u30 Z1519 30),(R Z7562 u82 82),(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u101 Z2734 101),Z3799,(R (R Z6891 u70 70) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20826 ok20826)
