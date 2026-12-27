import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s36793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 8707800048277673082928) (lf 57349)) (node (lf 10805813397) (lf 13087637600) (lf 10805813397) (lf 10805813397)) (node (lf 4094124059) (lf 8855274920576303972398) (lf 4094124059) (lf 4094124059)) (node (lf 1794259) (lf 7231817306008113594376) (lf 1794259) (lf 1794259))) (node (node (lf 7305658333200028598407) (lf 3391797) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 55528088969251) (lf 1135023667417153620) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 882782497342382092) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 6493992581253686394892) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 792721504878035080) (lf 3490145) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 163834346553390) (lf 7084306414808068325404) (lf 163834346553390) (lf 163834346553390)) (node (lf 40136939708425) (lf 16577101844) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177905) (lf 8707709957593427836942) (lf 16175177905) (lf 16175177905))) (node (node (lf 31338296188949) (lf 756690508633669660) (lf 31338296188949) (lf 31338296188949)) (node (lf 1532083) (lf 1080958479844114472) (lf 1532083) (lf 1532083)) (node (lf 13893165199) (lf 1112518862144634928) (lf 13893165199) (lf 13893165199)) (node (lf 8523833403) (lf 7305793443383040573466) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335431) (lf 3178773) (lf 114362497499206) (lf 1335431)) (node (lf 4228112399) (lf 1035935128356700206) (lf 4228112399) (lf 4228112399)) (node (lf 68723839311931) (lf 131949449314400) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510272543) (lf 90169080578056) (lf 6510272543) (lf 6510272543))) (node (node (lf 92919001325701) (lf 3309885) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905692565637) (lf 1035953271707844708) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568160) (lf 693632411363393550) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503794345) (lf 7305793435686459179020) (lf 15503794345) (lf 15503794345))) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (node (lf 1062952877965025420) (lf 7379481341585722294300) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399365) (lf 10335182874) (lf 14027399365) (lf 14027399365)) (node (lf 2023669) (lf 84672327663636) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 1080971123422527516) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 9371810772940340330536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 13154803780) (lf 14295916691) (lf 14295916691)) (node (lf 1711436586065690684) (lf 6936768493214165762080) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 2483200005) (lf 3326235) (lf 2483200005) (lf 2483200005)) (node (lf 35736342749209) (lf 1144021519816441908) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399665309) (lf 1112477078017802248) (lf 103916399665309) (lf 103916399665309)) (node (lf 7181475939) (lf 8707754990291166740488) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552966797) (lf 3211591) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503515811) (lf 138551552344184) (lf 15503515811) (lf 15503515811)) (node (lf 12953460897) (lf 1112496869630050318) (lf 12953460897) (lf 12953460897)) (node (lf 1007723) (lf 8707529813608332689422) (lf 1007723) (lf 1007723))) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 855780697969049742) (lf 963856088607408156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794253) (lf 1112503467907874848) (lf 1794253) (lf 1794253)) (node (lf 8121131109) (lf 96766955749396) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008792731) (lf 1026907585788018718) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 1026919682630516788) (lf 1515671) (lf 1515671)) (node (lf 1745093) (lf 16577822828) (lf 1745093) (lf 1745093)) (node (lf 16980549821) (lf 108862389141536) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 2617319431) (lf 2617319431)) (node (lf 12953329823) (lf 1035935129564659776) (lf 12953329823) (lf 12953329823)) (node (lf 9298023808194401697964) (lf 1062947927477813256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604257418382426148) (lf 81373255860236) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 10805698697) (lf 3244369) (lf 10805698697) (lf 10805698697)) (node (lf 92919941079177) (lf 1135001674298916888) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 792714901700608020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091565) (lf 8707583856803861233678) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838675991) (lf 3539327) (lf 5838675991) (lf 5838675991)) (node (lf 16174686383) (lf 94568603975710) (lf 16174686383) (lf 16174686383)) (node (lf 14027432077) (lf 936847139790258212) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 7674566195271317061658) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477269) (lf 107213658783784) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639541) (lf 116559776055380) (lf 8120639541) (lf 8120639541)) (node (lf 1108003719927611542) (lf 7231763262812585050120) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 7674737337554715590692) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 107764756545596) (lf 155655)) (node (lf 103914386137229) (lf 131952938975299) (lf 103914386137229) (lf 103914386137229)) (node (lf 8254873627) (lf 1080959575597514798) (lf 8254873627) (lf 8254873627)) (node (lf 16846119067) (lf 84671522357256) (lf 16846119067) (lf 16846119067))) (node (node (lf 9740061028098481635332) (lf 3522869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10773348921001831055364) (lf 1080981571400237142) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819325087) (lf 891811141905858572) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455))) (node (node (lf 936845490254889096) (lf 3424613) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 97318390243469) (lf 756690505747988508) (lf 97318390243469) (lf 97318390243469)) (node (lf 1477224663142154248) (lf 806234503587856410) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16174948529) (lf 8707745986390446866446) (lf 16174948529) (lf 16174948529))) (node (node (lf 10330428896601853558792) (lf 878297595318222876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64325255864357) (lf 9297942731852075089960) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513262256791076936) (lf 882808893070671932) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980599003) (lf 7674737332057157451802) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 3293461) (lf 1335443) (lf 1335443)) (node (lf 105014166282395) (lf 878304193998700596) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977629) (lf 114361222750288) (lf 35738221977629) (lf 35738221977629)) (node (lf 6107619359) (lf 7674638242969750470664) (lf 6107619359) (lf 6107619359))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8412490009117514285188) (lf 125357412778084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421873) (lf 720654009127665678) (lf 106115691421873) (lf 106115691421873)) (node (lf 16174882985) (lf 7674737324360576057356) (lf 16174882985) (lf 16174882985))) (node (node (lf 46730922074131) (lf 3482023) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 8855247889082935050268) (lf 4228259887) (lf 4228259887)) (node (lf 13490495625) (lf 806234503990509600) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 7674566191972782178324) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 1144021518205829148) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 1144006672785539112) (lf 516153) (lf 516153)) (node (lf 1744981) (lf 1062958375723958342) (lf 1744981) (lf 1744981)) (node (lf 16980598973) (lf 8707655924293503942688) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777241) (lf 107214866743354) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021021) (lf 1112485874110955528) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789603) (lf 129751499767816) (lf 15369789603) (lf 15369789603))) (node (node (lf 1216014783430647814) (lf 3424585) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1384489) (lf 774704908015468568) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 936826793187762190) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 6936669404126758780942) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 85769960816668) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794255) (lf 10737836064) (lf 1794255) (lf 1794255)) (node (lf 8389566549) (lf 103364025614356) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043492070650799079562) (lf 107212987891742) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466519) (lf 864793394579767354) (lf 1466519) (lf 1466519)) (node (lf 14295802005) (lf 6936606350433440595976) (lf 14295802005) (lf 14295802005)) (node (lf 17114816703) (lf 7231916400593078714404) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 4764852231) (lf 3195179) (lf 4764852231) (lf 4764852231)) (node (lf 12953329817) (lf 954873085252239432) (lf 12953329817) (lf 12953329817)) (node (lf 9298023808193998979228) (lf 12013600776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369789637) (lf 7231817308207136849932) (lf 15369789637) (lf 15369789637))) (node (node (lf 14027071631) (lf 3375445) (lf 14027071631) (lf 14027071631)) (node (lf 101716705222821) (lf 774706007795548188) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217821735768226848834) (lf 846775146168942612) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8855504637150434525356) (lf 7231862345302922264590) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893319) (lf 878297595049787416) (lf 10268893319) (lf 10268893319)) (node (lf 12953460909) (lf 94568604172318) (lf 12953460909) (lf 12953460909)) (node (lf 1941709) (lf 11006271524) (lf 1941709) (lf 1941709)) (node (lf 974935) (lf 7674584209669826576410) (lf 974935) (lf 974935))) (node (node (lf 88521223397525) (lf 1080971124227833896) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825541145) (lf 125355869110368) (lf 3825541145) (lf 3825541145)) (node (lf 14295834777) (lf 78074452492296) (lf 14295834777) (lf 14295834777)) (node (lf 3293443) (lf 114360215797796) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548899) (lf 3326221) (lf 129754989428796) (lf 548899)) (node (lf 6936696433977169445004) (lf 139651064365182) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221082) (lf 1035926877187604532) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138553096568988) (lf 7674566185375712411656) (lf 138553096568988) (lf 138553096568988))) (node (node (lf 9740205152083657170948) (lf 3473719) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 99517145063587) (lf 125353654517856) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 1112518859728715788) (lf 17114325151) (lf 17114325151)) (node (lf 15504007367) (lf 7305703363693911605260) (lf 15504007367) (lf 15504007367))) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 837764099160358940) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 846775146571595802) (lf 110514274869385) (lf 110514274869385)) (node (lf 958547) (lf 108861181181966) (lf 958547) (lf 958547))) (node (node (lf 10268893321) (lf 900805696709787676) (lf 10268893321) (lf 10268893321)) (node (lf 93091568007182266614972436) (lf 810740299956912168) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16174948553) (lf 12616958003) (lf 16174948553) (lf 16174948553)) (node (lf 17114816699) (lf 114359544709146) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 105014032031887) (lf 963877534721294388) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658630518499585720348) (lf 806222407751811080) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 12913288357932333449294) (lf 7305757404690416893960) (lf 12913288357932333449294) (lf 12913288357932333449294))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 1144039662764933220) (lf 1368103) (lf 1368103)) (node (lf 12953575585) (lf 806234502782550030) (lf 12953575585) (lf 12953575585)) (node (lf 126459139653800) (lf 129751768203276) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154436111) (lf 7822284264148849655836) (lf 3154436111) (lf 3154436111)) (node (lf 647235) (lf 792721503333777440) (lf 647235) (lf 647235)) (node (lf 2056403) (lf 7674584206371291693076) (lf 2056403) (lf 2056403))) (node (node (lf 32437673615379) (lf 837756396606275614) (lf 32437673615379) (lf 32437673615379)) (node (lf 417831) (lf 864786797510000686) (lf 417831) (lf 417831)) (node (lf 1531270608053633044) (lf 16577511494) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980549869) (lf 8707709967489032486944) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 11074117765) (lf 11074117765)) (node (lf 10625756950164884652056) (lf 1080971125435793466) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557073053) (lf 882780301741817864) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 6936615359831718608908) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3162443) (lf 11745222791) (lf 11745222791)) (node (lf 26940786647049) (lf 774706007527112728) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 1112518859862933518) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868458) (lf 8707556835206096961550) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7822230220957885309074) (lf 3416479) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369155862660497448) (lf 7084306415907579953182) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1925315) (lf 792723697793630244) (lf 1925315) (lf 1925315)) (node (lf 7852433461) (lf 107762072190996) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286173) (lf 107213927809064) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 1135009372222488634) (lf 1368215) (lf 1368215)) (node (lf 16443416725) (lf 8707493781512778776584) (lf 16443416725) (lf 16443416725)) (node (lf 17114734785) (lf 96768029491236) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 9597689991) (lf 9597689991)) (node (lf 303139) (lf 1035937878545055816) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 806229005090111500) (lf 4362592287) (lf 4362592287)) (node (lf 125909316706469) (lf 84671790792716) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14026907785) (lf 3490133) (lf 14026907785) (lf 14026907785)) (node (lf 12416524453) (lf 7895918118056491204636) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 936847138716516372) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 90169483231246) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 963877532842246168) (lf 10671546503) (lf 10671546503)) (node (lf 16174817457) (lf 1080950779504492574) (lf 16174817457) (lf 16174817457)) (node (lf 5436465223) (lf 1112492473865175088) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161204) (lf 7305703371390492999706) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 86322065875085) (lf 1144021519011135528) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622761) (lf 1144039661221429348) (lf 12416622761) (lf 12416622761)) (node (lf 117661972889752) (lf 7231790284410349322248) (lf 117661972889752) (lf 117661972889752)) (node (lf 3547567) (lf 103365904662576) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 8707800059272789360708) (lf 1204357)) (node (lf 2214846487) (lf 900815592314437678) (lf 2214846487) (lf 2214846487)) (node (lf 1126004372998078618) (lf 864793389479493690) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510305367) (lf 7231862342004387381256) (lf 6510305367) (lf 6510305367))) (node (node (lf 92919001325703) (lf 3440955) (lf 92919001325703) (lf 92919001325703)) (node (lf 95119098552453) (lf 131954482479200) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356162593) (lf 16577036300) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023753) (lf 7231970430594467725324) (lf 15504023753) (lf 15504023753))) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (node (lf 130304812884109) (lf 1080958479038808092) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646791) (lf 936833390257528858) (lf 1646791) (lf 1646791)) (node (lf 1007667) (lf 6493947549655459119124) (lf 1007667) (lf 1007667))) (node (node (lf 101715094446217) (lf 107212853477404) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996881045) (lf 9297996775047603634216) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933395) (lf 936856486645727300) (lf 5704933395) (lf 5704933395)) (node (lf 2072701) (lf 7305649331493499338784) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3195163) (lf 4630585349) (lf 4630585349)) (node (lf 855771900802187406) (lf 1035935128759353396) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115557187757) (lf 693629112828510216) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510223393) (lf 7674728314962298044424) (lf 6510223393) (lf 6510223393))) (node (node (lf 147336437276676) (lf 3260741) (lf 147336437276676) (lf 147336437276676)) (node (lf 11342766243) (lf 1144040762276560998) (lf 11342766243) (lf 11342766243)) (node (lf 12953559217) (lf 1112485874513608718) (lf 12953559217) (lf 12953559217)) (node (lf 7315742819) (lf 6936642382528994508814) (lf 7315742819) (lf 7315742819))) (node (node (lf 83418980840616371656237074) (lf 3252619) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 855780697969049742) (lf 9298023790048298139676) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 876635) (lf 1112496870838009888) (lf 876635) (lf 876635)) (node (lf 1728691) (lf 7231916391796985692180) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033204142098) (lf 954870333990141982) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93696104730989123072213014) (lf 837768498280611892) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 13959618640) (lf 14295916741) (lf 14295916741)) (node (lf 16980484285) (lf 8707745996286051516448) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 13221798021) (lf 13221798021)) (node (lf 10805829789) (lf 954870336271843392) (lf 10805829789) (lf 10805829789)) (node (lf 139100905971885) (lf 936847137911209992) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328745918501) (lf 6493920523659648335884) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 9597722761) (lf 3293515) (lf 9597722761) (lf 9597722761)) (node (lf 10920688686960707141640) (lf 837764098891923480) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 97926681115941660810297348) (lf 16577052686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307900350637) (lf 6936696425724523053070) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 837764099294576670) (lf 106114751783081) (lf 106114751783081)) (node (lf 8634058124478226382986) (lf 882803944261713956) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16980549813) (lf 8707800032884510294036) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944730714125) (lf 864783491928686632) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515577) (lf 1135012670757371968) (lf 1515577) (lf 1515577)) (node (lf 12618104419007622332438) (lf 5903597689503081414664) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17047716032) (lf 7305793448880598712356) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 11208351879) (lf 11208351879)) (node (lf 15235063971) (lf 1144024269602144328) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 1112479277309526028) (lf 8523341883) (lf 8523341883)) (node (lf 16443547845) (lf 7231844329804901122060) (lf 16443547845) (lf 16443547845))) (node (node (lf 11879587977) (lf 3211615) (lf 11879587977) (lf 11879587977)) (node (lf 12416524425) (lf 774711505353768988) (lf 12416524425) (lf 12416524425)) (node (lf 8486466154191170060422) (lf 1062930883906732052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974509) (lf 8707655914397899292686) (lf 1974509) (lf 1974509))) (node (node (lf 18143619768341) (lf 107212585238552) (lf 18143619768341) (lf 18143619768341)) (node (lf 483379) (lf 837764099965665320) (lf 483379) (lf 483379)) (node (lf 5302181903) (lf 1112497971423395888) (lf 5302181903) (lf 5302181903)) (node (lf 8523849851) (lf 7231970438291049119770) (lf 8523849851) (lf 8523849851))) (node (node (lf 10537361549) (lf 107214867365946) (lf 10537361549) (lf 10537361549)) (node (lf 12416524441) (lf 139649520484472) (lf 12416524441) (lf 12416524441)) (node (lf 1007707) (lf 81372987424776) (lf 1007707) (lf 1007707)) (node (lf 3490055) (lf 107763951239216) (lf 3490055) (lf 3490055)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 114361021104176) (lf 155653)) (node (lf 103914654638221) (lf 125355869429860) (lf 103914654638221) (lf 103914654638221)) (node (lf 8254890043) (lf 7379562416274619760686) (lf 8254890043) (lf 8254890043)) (node (lf 2056411) (lf 7305604282303086018568) (lf 2056411) (lf 2056411))) (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 55528894308389) (lf 117660831187030) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 882803942651101196) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 7231862344203410636812) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 936836692953890952) (lf 3514795) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 163834346553378) (lf 7379454319987958022172) (lf 163834346553378) (lf 163834346553378)) (node (lf 44535120453641) (lf 720660606197432346) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057660081) (lf 103363622961166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31337759285257) (lf 878294296783290396) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466531) (lf 6641611585233067819048) (lf 1466531) (lf 1466531)) (node (lf 114363102445710) (lf 11811577904) (lf 114363102445710) (lf 114363102445710)) (node (lf 8255266875) (lf 7674728324857902694426) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1597575) (lf 3195157) (lf 129755660517446) (lf 1597575)) (node (lf 86440483642843358226989070) (lf 1080971124630487086) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 33539064504349) (lf 135799215906830) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523620431) (lf 6936768480020026228744) (lf 8523620431) (lf 8523620431))) (node (node (lf 11342651529) (lf 3350935) (lf 11342651529) (lf 11342651529)) (node (lf 125906229436549) (lf 1080989264223535204) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779502624) (lf 806229005224329230) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16175112393) (lf 7674728317161321299980) (lf 16175112393) (lf 16175112393))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062952877763625100) (lf 8855220867485170778140) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455598217) (lf 12013748250) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056437) (lf 6051252713483388846100) (lf 2056437) (lf 2056437))) (node (node (lf 12416393353) (lf 85771236081692) (lf 12416393353) (lf 12416393353)) (node (lf 9002839869819446395028) (lf 1134999473396383784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698602707) (lf 16577495108) (lf 14698602707) (lf 14698602707)) (node (lf 1711436585663037500) (lf 7231916398394055458848) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 4630683653) (lf 4630683653)) (node (lf 53328528793625) (lf 878307492936286266) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021045) (lf 738665109102297096) (lf 139100906021045) (lf 139100906021045)) (node (lf 6778806307) (lf 108860778528776) (lf 6778806307) (lf 6778806307))) (node (node (lf 7527046286980775231620) (lf 3227975) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503581351) (lf 139651063988344) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 891790796242968590) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906726115) (lf 81373390077966) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (node (lf 104465350049934) (lf 963856090218020892) (lf 104465350049934) (lf 104465350049934)) (node (lf 1925325) (lf 1062937480237834272) (lf 1925325) (lf 1925325)) (node (lf 8121131093) (lf 7231970434992514236436) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008776339) (lf 1026927928028200990) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023609) (lf 1080962878159061044) (lf 2023609) (lf 2023609)) (node (lf 2007253) (lf 5903588682303826657288) (lf 2007253) (lf 2007253)) (node (lf 16980484285) (lf 8707800039481580060704) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4764803079) (lf 3506473) (lf 4764803079) (lf 4764803079)) (node (lf 10805813401) (lf 1080971125838446656) (lf 10805813401) (lf 10805813401)) (node (lf 9298023808194401697948) (lf 1062924286836965384) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604253569890156580) (lf 6051225687487578062860) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 11879440521) (lf 3260753) (lf 11879440521) (lf 11879440521)) (node (lf 11342766245) (lf 8855220865286147522584) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172895966150788) (lf 806241100255068180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127590573) (lf 87970459942926) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517438318590189256710) (lf 878288798956634136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751766697) (lf 1026915283644481566) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679557) (lf 936838890433151012) (lf 1679557) (lf 1679557)) (node (lf 991351) (lf 8707583863400931000346) (lf 991351) (lf 991351))) (node (node (lf 33537319477261) (lf 1026913083346157608) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543145) (lf 1080980470345105492) (lf 4362543145) (lf 4362543145)) (node (lf 14430150857) (lf 7305550239107557474312) (lf 14430150857) (lf 14430150857)) (node (lf 3195139) (lf 8707755005684329529380) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 8707755018878469062716) (lf 286727)) (node (lf 10537312397) (lf 131954482970736) (lf 10537312397) (lf 10537312397)) (node (lf 94905178124558541550665754) (lf 1080959576134516782) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980287645) (lf 6051252706886319079432) (lf 16980287645) (lf 16980287645))) (node (node (lf 9740205143286557491204) (lf 3359031) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10773348927598900822020) (lf 117660831383638) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325179) (lf 1112497969007476748) (lf 17114325179) (lf 17114325179)) (node (lf 1612353544697692230) (lf 90169349013516) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 936845490254872712) (lf 3457381) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 130304007577765) (lf 8855193845887406506012) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 792718200235491354) (lf 114912455614661) (lf 114912455614661)) (node (lf 16174948529) (lf 107761669537806) (lf 16174948529) (lf 16174948529))) (node (node (lf 10330428900450345598984) (lf 878300893853155356) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661720085) (lf 6862999535715749363752) (lf 33538661720085) (lf 33538661720085)) (node (lf 1513271052884099144) (lf 1112496872717058108) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16980598971) (lf 8707755000186771390490) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 3227927) (lf 1597587) (lf 1597587)) (node (lf 88521357582479) (lf 878307492533633076) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311925) (lf 2023475) (lf 68723839311925) (lf 68723839311925)) (node (lf 8523571231) (lf 8707655911099364409352) (lf 8523571231) (lf 8523571231))) (node (node (lf 1155211) (lf 3473729) (lf 1155211) (lf 1155211)) (node (lf 8412526037914533249156) (lf 1135032459752079460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421857) (lf 806232303759261710) (lf 106115691421857) (lf 106115691421857)) (node (lf 131956832239816) (lf 8707754992490189996044) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 46732801122323) (lf 3506545) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719375) (lf 7084387479601361141788) (lf 3288719375) (lf 3288719375)) (node (lf 1712329) (lf 1112479278651703328) (lf 1712329) (lf 1712329)) (node (lf 2056439) (lf 8707583860102396117012) (lf 2056439) (lf 2056439))) (node (node (lf 50029859676187) (lf 878294296917508126) (lf 50029859676187) (lf 50029859676187)) (node (lf 466983) (lf 9372080988917983051816) (lf 466983) (lf 466983)) (node (lf 46734814781461) (lf 13288128563) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599021) (lf 96767761055776) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074084997) (lf 3277089) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293661) (lf 1026922978950807610) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138605) (lf 846775145363636232) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772475619) (lf 5460875833932270125068) (lf 15772475619) (lf 15772475619))) (node (node (lf 1216014783430770703) (lf 3457353) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 22542605918217) (lf 7084252369413516525592) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 936847138313863182) (lf 1630403) (lf 1630403)) (node (lf 62129722712165) (lf 7231817309306648477710) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 1144000075715575836) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925327) (lf 12013797408) (lf 1925327) (lf 1925327)) (node (lf 8389566517) (lf 7305793440084505690132) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539944263818) (lf 1135014319085289502) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564839) (lf 900822191598796858) (lf 1564839) (lf 1564839)) (node (lf 16443416725) (lf 7231754255613330292744) (lf 16443416725) (lf 16443416725)) (node (lf 140204511772862) (lf 7305703376888051138596) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 4764917767) (lf 3244331) (lf 4764917767) (lf 4764917767)) (node (lf 864779649745649816) (lf 963880284506996808) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1564735) (lf 16577003528) (lf 1564735) (lf 1564735)) (node (lf 15369789605) (lf 7305604284502109274124) (lf 15369789605) (lf 15369789605))) (node (node (lf 14027202703) (lf 3391829) (lf 14027202703) (lf 14027202703)) (node (lf 97318121808009) (lf 6420178592157042720796) (lf 97318121808009) (lf 97318121808009)) (node (lf 98530627489893313900199942) (lf 846758101792555028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368015970476) (lf 7305649321597894688782) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429659287) (lf 878300893584719896) (lf 14429659287) (lf 14429659287)) (node (lf 16174686381) (lf 1144008873956327454) (lf 16174686381) (lf 16174686381)) (node (lf 1679501) (lf 12013830180) (lf 1679501) (lf 1679501)) (node (lf 2089207) (lf 90170288537626) (lf 2089207) (lf 2089207))) (node (node (lf 88521223397517) (lf 92367030345768) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 131952938975328) (lf 8120639529) (lf 8120639529)) (node (lf 14363033800) (lf 5682263782215928414216) (lf 14363033800) (lf 14363033800)) (node (lf 3318163) (lf 129753378816036) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 7674737355146901635140) (lf 9518817198302440767492)) (node (lf 1302559) (lf 878300895061114926) (lf 1302559) (lf 1302559)) (node (lf 1126004373065261234) (lf 1080962874132398132) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138553096503452) (lf 8707583853505326350344) (lf 138553096503452) (lf 138553096503452))) (node (node (lf 10268778631) (lf 3522871) (lf 10268778631) (lf 10268778631)) (node (lf 99517413499043) (lf 125357412614240) (lf 99517413499043) (lf 99517413499043)) (node (lf 9371810785588751483038) (lf 9395658764) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15503777959) (lf 7674638245168773726220) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (node (lf 103915460010125) (lf 864785696924631068) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 1112492472388780058) (lf 14027399367) (lf 14027399367)) (node (lf 958515) (lf 8707800029585975410702) (lf 958515) (lf 958515))) (node (node (lf 88520954912905) (lf 900827138327379996) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447589) (lf 9297969753449839362088) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080978823360118984) (lf 12617932860) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16846250171) (lf 129752707727386) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3473689) (lf 872488965) (lf 872488965)) (node (lf 7010483411371519295630) (lf 107214464090164) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658900734477227950108) (lf 1112467182413004808) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12913153246644708950046) (lf 8707709954294892953608) (lf 12913153246644708950046) (lf 12913153246644708950046))) (node (node (lf 147336437276676) (lf 3178821) (lf 147336437276676) (lf 147336437276676)) (node (lf 3154452519) (lf 1080990367493259366) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 1112479277443743758) (lf 106115557171361) (lf 106115557171361)) (node (lf 131956832010408) (lf 5682263785514463297550) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (node (lf 11142112670088899641358) (lf 864776896805077020) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 745551) (lf 846764694902824992) (lf 745551) (lf 745551)) (node (lf 2056371) (lf 8707601874500905631764) (lf 2056371) (lf 2056371))) (node (node (lf 50031738740763) (lf 878304192522305566) (lf 50031738740763) (lf 50031738740763)) (node (lf 417815) (lf 900815594529030190) (lf 417815) (lf 417815)) (node (lf 1531287650685304852) (lf 1062963873282097232) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2072821) (lf 103364830920736) (lf 2072821) (lf 2072821)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 13221601413) (lf 13221601413)) (node (lf 10625756967207516225564) (lf 107214866939962) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 891811141637423112) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520133) (lf 7305550241306580729868) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 11745353871) (lf 3195211) (lf 11745353871) (lf 11745353871)) (node (lf 31338833158153) (lf 774711505085333528) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042054213) (lf 9529876494) (lf 55531042054213) (lf 55531042054213)) (node (lf 1639378441399517284) (lf 84671925010446) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369155863667154990) (lf 9297915704756752678942) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1925339) (lf 806241101328810020) (lf 1925339) (lf 1925339)) (node (lf 112434676557187076642734132) (lf 7674737328758622568468) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 18143888236565) (lf 878297596123529256) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023591) (lf 900825490133680192) (lf 2023591) (lf 2023591)) (node (lf 1761367) (lf 76974940848136) (lf 1761367) (lf 1761367)) (node (lf 16980517057) (lf 7231970443788607258660) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 10134560903) (lf 3440943) (lf 10134560903) (lf 10134560903)) (node (lf 319523) (lf 1080973874818842696) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 1112473779751305228) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 6051252709085342334988) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879587981) (lf 3359063) (lf 11879587981) (lf 11879587981)) (node (lf 11342749833) (lf 711654509474201628) (lf 11342749833) (lf 11342749833)) (node (lf 8486466157489772093634) (lf 936830094340128788) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722499121) (lf 7231916388498450808846) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429708439) (lf 107212585041944) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320616) (lf 86869472444446) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 663631) (lf 882803945067020336) (lf 663631) (lf 663631)) (node (lf 1693419988264583224) (lf 7674638252865355120666) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 103914386186389) (lf 95669055479854) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416622745) (lf 131952939040880) (lf 12416622745) (lf 12416622745)) (node (lf 14362935448) (lf 7305577260705321746440) (lf 14362935448) (lf 14362935448)) (node (lf 3358983) (lf 7305793455477668479024) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 114362363281476) (lf 1335429)) (node (lf 2214846479) (lf 900827139535339566) (lf 2214846479) (lf 2214846479)) (node (lf 1548349) (lf 1135009369001033786) (lf 1548349) (lf 1548349)) (node (lf 8523620443) (lf 7305649318299359805448) (lf 8523620443) (lf 8523620443))) (node (node (lf 110511187370119) (lf 3522875) (lf 110511187370119) (lf 110511187370119)) (node (lf 125905692598437) (lf 13087211616) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010417) (lf 666610813599121422) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504023721) (lf 7305757406889440149516) (lf 15504023721) (lf 15504023721))) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (node (lf 846773498580074636) (lf 94568469954588) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490512009) (lf 936847139119169562) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 7231817312605183361044) (lf 811059) (lf 811059))) (node (node (lf 10268876937) (lf 1026906486276390940) (lf 10268876937) (lf 10268876937)) (node (lf 134702859460773) (lf 9371783751342576058408) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151123) (lf 1062957276212330564) (lf 5839151123) (lf 5839151123)) (node (lf 1711436586065756268) (lf 7674584212968361459744) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1409392645) (lf 3244315) (lf 1409392645) (lf 1409392645)) (node (lf 855771900802154638) (lf 1080971125033140276) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115557187741) (lf 806229004821676040) (lf 106115557187741) (lf 106115557187741)) (node (lf 193520556703776) (lf 8707745983091911983112) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 10537246853) (lf 3293509) (lf 10537246853) (lf 10537246853)) (node (lf 11745435815) (lf 131954482544752) (lf 11745435815) (lf 11745435815)) (node (lf 12953559201) (lf 846754799298174990) (lf 12953559201) (lf 12953559201)) (node (lf 8255283307) (lf 7231790287708884205582) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840614172431630340) (lf 3375481) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465417232550) (lf 900805695434719260) (lf 104465417232550) (lf 104465417232550)) (node (lf 1486246157188972610) (lf 891811143248035872) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9224480056518695862450) (lf 7305703368091958116372) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404369013426501156891) (lf 963877533244899358) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515699) (lf 864790096044884020) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 16577593424) (lf 14295916693) (lf 14295916693)) (node (lf 2072765) (lf 107762877497376) (lf 2072765) (lf 2072765)))) (node (node (node (lf 1105927) (lf 3375401) (lf 1105927) (lf 1105927)) (node (lf 106113677910173) (lf 107215269396544) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971869) (lf 936823497270362120) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162274341) (lf 6936642381429482881036) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10805698701) (lf 3342667) (lf 10805698701) (lf 10805698701)) (node (lf 10920724715757726105608) (lf 864785696656195608) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940565910645915652) (lf 806229005626982420) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639725) (lf 7231844330904412749838) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677910035) (lf 3408255) (lf 1677910035) (lf 1677910035)) (node (lf 11879702697) (lf 900814494077878302) (lf 11879702697) (lf 11879702697)) (node (lf 14027432133) (lf 1112496871106445348) (lf 14027432133) (lf 14027432133)) (node (lf 16443547861) (lf 114359142055956) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537051025429) (lf 878307491728326696) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543157) (lf 1080973873275338824) (lf 4362543157) (lf 4362543157)) (node (lf 14430134471) (lf 6051171642093026263048) (lf 14430134471) (lf 14430134471)) (node (lf 139654890127552) (lf 7674728330355460833316) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 13355835527) (lf 13355835527)) (node (lf 1017911383462019235) (lf 116561319559252) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228243487) (lf 806241099718197260) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 7674566187574735667212) (lf 16443547813) (lf 16443547813))) (node (node (lf 14027071625) (lf 3318163) (lf 14027071625) (lf 14027071625)) (node (lf 6789194545579406164104) (lf 6420223628153316507676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466157489704943750) (lf 1112518860265586708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177937) (lf 96766553096206) (lf 16175177937) (lf 16175177937))) (node (node (lf 13745439023113) (lf 1135014318682636312) (lf 13745439023113) (lf 13745439023113)) (node (lf 417827) (lf 864785697729937448) (lf 417827) (lf 417827)) (node (lf 647183) (lf 936845484885434416) (lf 647183) (lf 647183)) (node (lf 8389615723) (lf 7305757414586021543962) (lf 8389615723) (lf 8389615723))) (node (node (lf 12684861595) (lf 107215270019136) (lf 12684861595) (lf 12684861595)) (node (lf 864792845361676440) (lf 7084360467899201519662) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 745499) (lf 6051225685288554807304) (lf 745499) (lf 745499)) (node (lf 3178761) (lf 7674737344151785357360) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 129754184122416) (lf 286725)) (node (lf 10805813389) (lf 125357413204068) (lf 10805813389) (lf 10805813389)) (node (lf 4228341787) (lf 8412580084404233699374) (lf 4228341787) (lf 4228341787)) (node (lf 1794203) (lf 7674539163777948139528) (lf 1794203) (lf 1794203))) (node (node (lf 22541666164743) (lf 3473717) (lf 22541666164743) (lf 22541666164743)) (node (lf 10773132748219717271556) (lf 1026938372113596502) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114341567) (lf 882782500765073420) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 7305649320498383061004) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 936845489046913160) (lf 3375461) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1342130966965370914) (lf 7822176177757792567324) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 44535120437257) (lf 806232304564568090) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974481) (lf 7305793436785970806798) (lf 1974481) (lf 1974481))) (node (node (lf 31338296188937) (lf 107213927710748) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466515) (lf 6862972514117985091624) (lf 1466515) (lf 1466515)) (node (lf 1712209) (lf 12013928496) (lf 1712209) (lf 1712209)) (node (lf 17114833147) (lf 8707745992987516633114) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1204363) (lf 3227925) (lf 129756331606096) (lf 1204363)) (node (lf 88521357615255) (lf 107214061633582) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860085) (lf 135800021213210) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510207007) (lf 7231916385199915925512) (lf 6510207007) (lf 6510207007))) (node (node (lf 13490135177) (lf 3375425) (lf 13490135177) (lf 13490135177)) (node (lf 6641602578041397330052) (lf 1080989267981631588) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238511067168) (lf 693632415926796302) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16175112361) (lf 8707745985290935238668) (lf 16175112361) (lf 16175112361))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488437388) (lf 6862999529118679597084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646789) (lf 16577151002) (lf 1646789) (lf 1646789)) (node (lf 2007267) (lf 6936696429023057936404) (lf 2007267) (lf 2007267))) (node (node (lf 6789122479188201341064) (lf 107212853674012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002857884217955877012) (lf 1080956277599633448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 936857586157355078) (lf 14430134419) (lf 14430134419)) (node (lf 16980599021) (lf 7305703374689027883040) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293663) (lf 900827140340645946) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399599773) (lf 806234502379896840) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 8707800026287440527368) (lf 15504023779) (lf 15504023779))) (node (node (lf 1171471) (lf 3342663) (lf 1171471) (lf 1171471)) (node (lf 15503515783) (lf 1144052856904466556) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 891811142040076302) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 6051225688587089690638) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108525703317) (lf 3506553) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 9371909845535072895004) (lf 1450033) (lf 1450033)) (node (lf 1679499) (lf 1062947929088426016) (lf 1679499) (lf 1679499)) (node (lf 8121131061) (lf 7305757411287486660628) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073901723) (lf 1035935127282958366) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564851) (lf 98967590207540) (lf 1564851) (lf 1564851)) (node (lf 1745045) (lf 6051162634893771505672) (lf 1745045) (lf 1745045)) (node (lf 2089087) (lf 114359947362336) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3522857) (lf 1543626759) (lf 1543626759)) (node (lf 106113677893785) (lf 107215269593152) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401632412) (lf 1112518859460280328) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418382180388) (lf 6493947545257412608012) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 14026924169) (lf 3293521) (lf 14026924169) (lf 14026924169)) (node (lf 11879653543) (lf 810731503863889944) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 1112485874916261908) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167116) (lf 6493992582353198022670) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893331) (lf 107213927677976) (lf 10268893331) (lf 10268893331)) (node (lf 11879686313) (lf 1035922482899238942) (lf 11879686313) (lf 11879686313)) (node (lf 15906480325) (lf 1112503468176310308) (lf 15906480325) (lf 15906480325)) (node (lf 1040503) (lf 87971265249306) (lf 1040503) (lf 1040503))) (node (node (lf 33537050976269) (lf 1026927928699289640) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543129) (lf 1144030865128407124) (lf 4362543129) (lf 4362543129)) (node (lf 14430150809) (lf 7674485120582419595272) (lf 14430150809) (lf 14430150809)) (node (lf 3227907) (lf 108862657576996) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3260685) (lf 108864268189756) (lf 286739)) (node (lf 12684861589) (lf 13087637624) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559963) (lf 837768493180338228) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553096569036) (lf 6936696422425988169736) (lf 138553096569036) (lf 138553096569036))) (node (node (lf 9740205152082650513412) (lf 3408183) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10773348927599102173188) (lf 1135024766928781398) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12819226783) (lf 936847138179645452) (lf 12819226783) (lf 12819226783)) (node (lf 1612353544697692198) (lf 6936768482219049484300) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (node (lf 103915728511117) (lf 9297915703657241051164) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 806241100657721370) (lf 13490512069) (lf 13490512069)) (node (lf 1007733) (lf 7674737325460087685134) (lf 1007733) (lf 1007733))) (node (node (lf 10268893333) (lf 878304192388087836) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593337380) (lf 7084360464600666636328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513271053890756686) (lf 891816092325429308) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17114816747) (lf 108861986488346) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597603) (lf 3375385) (lf 1597603) (lf 1597603)) (node (lf 105014166282383) (lf 900827139937992756) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311901) (lf 806221308240166920) (lf 68723839311901) (lf 68723839311901)) (node (lf 8523538463) (lf 96766150443016) (lf 8523538463) (lf 8523538463))) (node (node (lf 1171595) (lf 3506497) (lf 1171595) (lf 1171595)) (node (lf 8412526040113556504708) (lf 1135032463510175844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575613) (lf 1112477078420455438) (lf 12953575613) (lf 12953575613)) (node (lf 131956832239784) (lf 108861046964236) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 29139004497941) (lf 3539313) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189316623) (lf 837755299040804892) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399305) (lf 792721498770374688) (lf 14027399305) (lf 14027399305)) (node (lf 2023651) (lf 87970862596116) (lf 2023651) (lf 2023651))) (node (node (lf 32437539397651) (lf 878297595452440606) (lf 32437539397651) (lf 32437539397651)) (node (lf 466967) (lf 810743601981456430) (lf 466967) (lf 466967)) (node (lf 64327135043605) (lf 13289021510) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067180221) (lf 7231970441589584003104) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13221568645) (lf 3326241) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293657) (lf 1026927929907249210) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138589) (lf 882780298319126536) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 6051171644292049518604) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593105864873598982) (lf 3490121) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 26940786663433) (lf 7379400274593406222360) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 1112503466699915278) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 7305604285601620901902) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446953) (lf 1144000075715772444) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695883) (lf 10738393120) (lf 1695883) (lf 1695883)) (node (lf 7852564565) (lf 7674728321559367811092) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618171440365453450) (lf 1144021518340046878) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564823) (lf 102266124894266) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 7305541231908302716936) (lf 16443416773) (lf 16443416773)) (node (lf 17114833137) (lf 7674638258362913259556) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 4765048839) (lf 4765048839)) (node (lf 1335331) (lf 109964249792584) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 806222408020246540) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681093) (lf 7674539165976971395084) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10805682313) (lf 3424597) (lf 10805682313) (lf 10805682313)) (node (lf 11879653541) (lf 6862900449926877265948) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 882803943187972116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298226494919463764140) (lf 7674584203072756809742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 878307490654584856) (lf 10671546515) (lf 10671546515)) (node (lf 12953460905) (lf 6862972508620426952734) (lf 12953460905) (lf 12953460905)) (node (lf 15906480269) (lf 846773490995847216) (lf 15906480269) (lf 15906480269)) (node (lf 2023655) (lf 6936768489915630878746) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638235) (lf 107213658980392) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 11543707744) (lf 8120639513) (lf 8120639513)) (node (lf 117661972889752) (lf 6051198663690790535176) (lf 117661972889752) (lf 117661972889752)) (node (lf 3326211) (lf 7305757426680649449520) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3211535) (lf 8707755023276515573828) (lf 1106053)) (node (lf 18144022454287) (lf 878304193596047406) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 1135006070466150452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135026967093543068) (lf 87970057289736) (lf 1135026967093543068) (lf 1135026967093543068))) (node (node (lf 11342520455) (lf 3359035) (lf 11342520455) (lf 11342520455)) (node (lf 125906229436579) (lf 126456924258400) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 12013633548) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 8707655913298387664908) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5570256915) (lf 3457383) (lf 5570256915) (lf 5570256915)) (node (lf 130304812884133) (lf 900814493943660572) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399367) (lf 882803943590625306) (lf 14027399367) (lf 14027399367)) (node (lf 1007715) (lf 114358739402766) (lf 1007715) (lf 1007715))) (node (node (lf 101715631349909) (lf 954848892238331932) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973625493) (lf 7084387486198430908456) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 891820490371940420) (lf 5839167571) (lf 5839167571)) (node (lf 16846119099) (lf 6493992592248802672672) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3490073) (lf 1409359877) (lf 1409359877)) (node (lf 720663361889681550) (lf 1026919680415924276) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11658900736126696718364) (lf 806225706286743560) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 12913288357932333383710) (lf 103363220307976) (lf 12913288357932333383710) (lf 12913288357932333383710))) (node (node (lf 17985282052) (lf 3195205) (lf 17985282052) (lf 17985282052)) (node (lf 6912548903) (lf 126456924405862) (lf 6912548903) (lf 6912548903)) (node (lf 12953559225) (lf 792711603165724686) (lf 12953559225) (lf 12953559225)) (node (lf 131956697792680) (lf 6051198666989325418510) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 83417800140907063963435012) (lf 3506547) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524477583) (lf 8412580074508629049372) (lf 97318524477583) (lf 97318524477583)) (node (lf 876623) (lf 846775146974248992) (lf 876623) (lf 876623)) (node (lf 1859795) (lf 90169885884436) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 878307491057238046) (lf 50031738707987) (lf 50031738707987)) (node (lf 516135) (lf 95669055127598) (lf 516135) (lf 516135)) (node (lf 1531287650685190164) (lf 13959299123) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980549821) (lf 7305793446681575456800) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 11074183301) (lf 11074183301)) (node (lf 10625756967207516225560) (lf 1135014320964337722) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472861) (lf 1112497968739041288) (lf 139101174472861) (lf 139101174472861)) (node (lf 55531981545509) (lf 8707502790911056789516) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13892837519) (lf 3244363) (lf 13892837519) (lf 13892837519)) (node (lf 31339370061833) (lf 8412471985918548705304) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953868501719538221060) (lf 12013649934) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639378441600868452) (lf 6051252710184853962766) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369155863667154984) (lf 783720903766032414) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1794187) (lf 846766893926080548) (lf 1794187) (lf 1794187)) (node (lf 16980549861) (lf 8707754996888236507156) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236557) (lf 878300894658461736) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 105564659777600) (lf 2023575) (lf 2023575)) (node (lf 5839151175) (lf 5460875831733246869512) (lf 5839151175) (lf 5839151175)) (node (lf 17047716080) (lf 7305757420083579682852) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 11208302727) (lf 11208302727)) (node (lf 811043) (lf 109964249989192) (lf 811043) (lf 811043)) (node (lf 4228341807) (lf 806232303625043980) (lf 4228341807) (lf 4228341807)) (node (lf 15906676933) (lf 6493974566855176880140) (lf 15906676933) (lf 15906676933))) (node (node (lf 14027071629) (lf 3424599) (lf 14027071629) (lf 14027071629)) (node (lf 12416589993) (lf 711654511084814364) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 1062930883168067604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 202317723697200) (lf 7305703364793423233038) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 14429642887) (lf 1026904287253135384) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 783720904437121064) (lf 1466419) (lf 1466419)) (node (lf 5436465167) (lf 1112496871911751728) (lf 5436465167) (lf 5436465167)) (node (lf 206716307161144) (lf 8707655920994969059354) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 10537361557) (lf 107214062059566) (lf 10537361557) (lf 10537361557)) (node (lf 12953526441) (lf 1135039059036438640) (lf 12953526441) (lf 12953526441)) (node (lf 14228717720) (lf 7674512142180183867400) (lf 14228717720) (lf 14228717720)) (node (lf 3383707) (lf 7674728336952530599984) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 129755526299716) (lf 1597573)) (node (lf 2080595983) (lf 954870335063883822) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026805) (lf 1135012667535917120) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510305311) (lf 7674584199774221926408) (lf 6510305311) (lf 6510305311))) (node (node (lf 11342520453) (lf 3195197) (lf 11342520453) (lf 11342520453)) (node (lf 125906229469349) (lf 138551552344160) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 806225706689396750) (lf 35738221944865) (lf 35738221944865)) (node (lf 16175128777) (lf 8707709956493916209164) (lf 16175128777) (lf 16175128777))) (node (node (lf 14161191059) (lf 3195245) (lf 14161191059) (lf 14161191059)) (node (lf 1062952877965025444) (lf 1135001674567352348) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13490512009) (lf 1112503467505221658) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 7674539170375017906196) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 1026927927893983260) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 864783495485456424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1112518863486812228) (lf 14430150867) (lf 14430150867)) (node (lf 14020088513050675347516) (lf 8707601881097975398432) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3277083) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 107214464286772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472891) (lf 1112473779482869768) (lf 139101174472891) (lf 139101174472891)) (node (lf 1859683) (lf 107761266884616) (lf 1859683) (lf 1859683))) (node (node (lf 11610988677) (lf 3342661) (lf 11610988677) (lf 11610988677)) (node (lf 11342766215) (lf 1135039060579942512) (lf 11342766215) (lf 11342766215)) (node (lf 12953526449) (lf 846775145766289422) (lf 12953526449) (lf 12953526449)) (node (lf 893035) (lf 7305577264003856629774) (lf 893035) (lf 893035))) (node (node (lf 83418980840616371454885892) (lf 3408249) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 96768768655502) (lf 954848890963263516) (lf 96768768655502) (lf 96768768655502)) (node (lf 1695949) (lf 936836688792412192) (lf 1695949) (lf 1695949)) (node (lf 2007157) (lf 7674638249566820237332) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426366930962) (lf 86867861594142) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564857) (lf 900818893063913524) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 15838576691) (lf 14295916741) (lf 14295916741)) (node (lf 16980549869) (lf 7674737335355692335136) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1006706695) (lf 3408169) (lf 1006706695) (lf 1006706695)) (node (lf 10805829785) (lf 1026926277485690944) (lf 10805829785) (lf 10805829785)) (node (lf 139100905906333) (lf 1112503466297262088) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328208785445) (lf 7231790286609372577804) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11879440525) (lf 3178833) (lf 11879440525) (lf 11879440525)) (node (lf 10920724719606218145800) (lf 900814493675225112) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412670172896167502018) (lf 720657307662549012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104396091621) (lf 7305631307199385174030) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (node (lf 12953460911) (lf 954857689606422558) (lf 12953460911) (lf 12953460911)) (node (lf 1712333) (lf 891811143516471332) (lf 1712333) (lf 1712333)) (node (lf 16443547829) (lf 129752305074196) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537051025421) (lf 900827139132686376) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 109962706485320) (lf 3825639465) (lf 3825639465)) (node (lf 14430134423) (lf 6493893499862860808200) (lf 14430134423) (lf 14430134423)) (node (lf 17047617728) (lf 8707745998485074772004) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 13355901063) (lf 3309873) (lf 13355901063) (lf 13355901063)) (node (lf 1351717) (lf 1080980471888609364) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1112485874379390988) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 8707583855704349605900) (lf 15369543845) (lf 15369543845))) (node (node (lf 14027202697) (lf 3342687) (lf 14027202697) (lf 14027202697)) (node (lf 163831125229602) (lf 6641584557038233780252) (lf 163831125229602) (lf 163831125229602)) (node (lf 1646665) (lf 9932529684) (lf 1646665) (lf 1646665)) (node (lf 16175177905) (lf 7231970431693979353102) (lf 16175177905) (lf 16175177905))) (node (node (lf 18143619768329) (lf 1144021517937393688) (lf 18143619768329) (lf 18143619768329)) (node (lf 417811) (lf 900814494748966952) (lf 417811) (lf 417811)) (node (lf 14027448519) (lf 936847140595564592) (lf 14027448519) (lf 14027448519)) (node (lf 8389615707) (lf 8707709964190497603610) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 109964250415176) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 8855247898978539700270) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 6493947543058389352456) (lf 6107586587) (lf 6107586587)) (node (lf 3211529) (lf 8707755012281399296048) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 548869) (lf 3178765) (lf 7305793462074738245692) (lf 548869)) (node (lf 12684894365) (lf 126456924831846) (lf 12684894365) (lf 12684894365)) (node (lf 8254906427) (lf 900815589428756526) (lf 8254906427) (lf 8254906427)) (node (lf 14698569883) (lf 8707556831907562078216) (lf 14698569883) (lf 14698569883))) (node (node (lf 40134926082057) (lf 3506485) (lf 40134926082057) (lf 40134926082057)) (node (lf 10773348927599102173218) (lf 1026938375871692886) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12819325103) (lf 1112496869495832588) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 7674584201973245181964) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 936845490254889100) (lf 3391845) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 103915728511141) (lf 7895963154052764991516) (lf 103915728511141) (lf 103915728511141)) (node (lf 1477220814650114056) (lf 738675004706947098) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1974449) (lf 7674728318260832927758) (lf 1974449) (lf 1974449))) (node (node (lf 10330428900450345598996) (lf 783712106397941788) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482805) (lf 7084333443002902364200) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 16577331248) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980599019) (lf 107762474844186) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597579) (lf 3277077) (lf 1597579) (lf 1597579)) (node (lf 88521357615247) (lf 1135014320159031342) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860061) (lf 135800423866400) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620383) (lf 7305703361494888349704) (lf 8523620383) (lf 8523620383))) (node (node (lf 13490266249) (lf 3408193) (lf 13490266249) (lf 13490266249)) (node (lf 8412526040113757855906) (lf 125353654681700) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208974138999439392) (lf 1112473779885522958) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15369576617) (lf 107761535320076) (lf 15369576617) (lf 15369576617))) (node (node (lf 29138736029715) (lf 3441009) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 810733701276532764) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 738678303241830432) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 7231844334202947633172) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 466995) (lf 1134999473396580392) (lf 466995) (lf 466995)) (node (lf 8043744303020015894674) (lf 1112503470458011718) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072827) (lf 7674638256163890004000) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9463472261) (lf 3178785) (lf 9463472261) (lf 9463472261)) (node (lf 35736342732825) (lf 954870335869190202) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021037) (lf 806241099449761800) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772459235) (lf 114358336749576) (lf 15772459235) (lf 15772459235))) (node (node (lf 1216014782356905990) (lf 3375433) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8486285992611741450374) (lf 6198808653873847435288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 1112497969141694478) (lf 581699) (lf 581699)) (node (lf 137454793089250) (lf 6493947546356924235790) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 99516071190661) (lf 3539321) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416622121) (lf 1080949679992864796) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695939) (lf 1062937480976498720) (lf 1695939) (lf 1695939)) (node (lf 8389566565) (lf 8707709960891962720276) (lf 8389566565) (lf 8389566565))) (node (node (lf 6862900449933387776138) (lf 1080971123556745246) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466535) (lf 1135006073687605300) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 6493884492663606050824) (lf 16443416773) (lf 16443416773)) (node (lf 1720444884832141374) (lf 129753110380576) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 2617368583) (lf 2617368583)) (node (lf 12953329821) (lf 1135014321366990912) (lf 12953329821) (lf 12953329821)) (node (lf 9298010295745849426076) (lf 9127223304) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676963) (lf 6936669403027247153164) (lf 15906676963) (lf 15906676963))) (node (node (lf 11879587983) (lf 3342673) (lf 11879587983) (lf 11879587983)) (node (lf 11342766217) (lf 6198817663272125448220) (lf 11342766217) (lf 11342766217)) (node (lf 56630687899719) (lf 846758097833058324) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368016167084) (lf 6936714440123032567822) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671562903) (lf 783709907374686232) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 1080958479173025822) (lf 132503030833321) (lf 132503030833321)) (node (lf 13758931085) (lf 1062947929356861476) (lf 13758931085) (lf 13758931085)) (node (lf 974951) (lf 7231862351899992031258) (lf 974951) (lf 974951))) (node (node (lf 10478020867438799962132) (lf 1035935127954047016) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120705081) (lf 1144031964640034902) (lf 8120705081) (lf 8120705081)) (node (lf 14430052505) (lf 8707502788712033533960) (lf 14430052505) (lf 14430052505)) (node (lf 3252619) (lf 8707800041680603316260) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3293453) (lf 114361826410556) (lf 548883)) (node (lf 12684861581) (lf 138551552737404) (lf 12684861581) (lf 12684861581)) (node (lf 138001394393243) (lf 864790090944610356) (lf 138001394393243) (lf 138001394393243)) (node (lf 119860996178076) (lf 7231844327605877866504) (lf 119860996178076) (lf 119860996178076))) (node (node (lf 9740205152083657170950) (lf 3424567) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 95119098552483) (lf 1144031966183538774) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 1112503466565697548) (lf 17114325167) (lf 17114325167)) (node (lf 13208400238163494748198) (lf 7231916387398939181068) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 130304812916909) (lf 810742501396086812) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 1112485875318915098) (lf 13490512069) (lf 13490512069)) (node (lf 958563) (lf 8707754993589701623822) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 878307490923020316) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593337364) (lf 7379508369780556333096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948559) (lf 1112497972228702268) (lf 16174948559) (lf 16174948559)) (node (lf 17114816731) (lf 8707800036183045177370) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87421577519247) (lf 954870335466537012) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810909) (lf 639585917299965960) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523472927) (lf 7231970428395444469768) (lf 8523472927) (lf 8523472927))) (node (node (lf 1269899) (lf 3522881) (lf 1269899) (lf 1269899)) (node (lf 8412526040113757855876) (lf 1144039659006836836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575601) (lf 738668407637180430) (lf 12953575601) (lf 12953575601)) (node (lf 1080990369708572840) (lf 114358605185036) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (node (lf 34637904994319) (lf 7379562406379015110684) (lf 34637904994319) (lf 34637904994319)) (node (lf 1646729) (lf 806241101060374560) (lf 1646729) (lf 1646729)) (node (lf 2056419) (lf 7231862348601457147924) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 878300893987373086) (lf 50031738724379) (lf 50031738724379)) (node (lf 516147) (lf 837765199745728558) (lf 516147) (lf 516147)) (node (lf 1531287650685304900) (lf 13288529990) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980598973) (lf 7305757417884556427296) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 10000375941) (lf 10000375941)) (node (lf 10625612834976808796184) (lf 1035935129162006586) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472885) (lf 882803942382665736) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 6493893502061884063756) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10671480967) (lf 3539273) (lf 10671480967) (lf 10671480967)) (node (lf 31339370061861) (lf 8855139800492854706200) (lf 31339370061861) (lf 31339370061861)) (node (lf 1859779) (lf 1062947927880466446) (lf 1859779) (lf 1859779)) (node (lf 1639371844329750628) (lf 7674539167076483022862) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1369129474381430824) (lf 774711505487986718) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794243) (lf 16577200160) (lf 1794243) (lf 1794243)) (node (lf 7852564533) (lf 8707745989688981749780) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618172539877081226) (lf 94569274826792) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023615) (lf 1080966176693944378) (lf 2023615) (lf 2023615)) (node (lf 14295802005) (lf 7674476113383164837896) (lf 14295802005) (lf 14295802005)) (node (lf 17114833089) (lf 8707655926492527198244) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 79187223900077411688054791) (lf 3326251) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 2617548835) (lf 1026930679290298440) (lf 2617548835) (lf 2617548835)) (node (lf 4362592303) (lf 806225706555179020) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681061) (lf 8707556834106585333772) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 11879424137) (lf 3473749) (lf 11879424137) (lf 11879424137)) (node (lf 101716168319113) (lf 7084261378811794538524) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821732469624815622) (lf 891811142442729492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298240007367613317292) (lf 8707601871202370748430) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429642899) (lf 900827138058944536) (lf 14429642899) (lf 14429642899)) (node (lf 16174686377) (lf 8855220868584682405918) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 846775148047990832) (lf 1695823) (lf 1695823)) (node (lf 2023639) (lf 7231916395095520575514) (lf 2023639) (lf 2023639))) (node (node (lf 10805813403) (lf 1135014319756378152) (lf 10805813403) (lf 10805813403)) (node (lf 12953526453) (lf 1080989266438127716) (lf 12953526453) (lf 12953526453)) (node (lf 14363033752) (lf 6936642379230459625480) (lf 14363033752) (lf 14363033752)) (node (lf 3514795) (lf 8707709976285125509168) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 108864805060676) (lf 1138821)) (node (lf 2214846491) (lf 878307492130979886) (lf 2214846491) (lf 2214846491)) (node (lf 1126003273486450842) (lf 1035926878395613236) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138552693850268) (lf 6936714436824497684488) (lf 138552693850268) (lf 138552693850268))) (node (node (lf 13490004103) (lf 3391803) (lf 13490004103) (lf 13490004103)) (node (lf 99517413531813) (lf 131948912312387) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356260913) (lf 9396215820) (lf 35738356260913) (lf 35738356260913)) (node (lf 16175128805) (lf 96766418878476) (lf 16175128805) (lf 16175128805))) (node (node (lf 82814444134824463330082835) (lf 3506535) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130303739076749) (lf 94568469757980) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 891811142845382682) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007699) (lf 129751902421006) (lf 1007699) (lf 1007699))) (node (node (lf 10805780629) (lf 954870333855924252) (lf 10805780629) (lf 10805780629)) (node (lf 134702591025317) (lf 837761897721184296) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107603027) (lf 1112497972765573188) (lf 6107603027) (lf 6107603027)) (node (lf 9372081034554964132026) (lf 7231862355198526914592) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483101701) (lf 3162395) (lf 2483101701) (lf 2483101701)) (node (lf 855771900802187414) (lf 1026927929504596020) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557187765) (lf 1112470480947937288) (lf 106115557187765) (lf 106115557187765)) (node (lf 12913288354633530064926) (lf 7305793433487435923464) (lf 12913288354633530064926) (lf 12913288354633530064926))) (node (node (lf 17985404941) (lf 3227973) (lf 17985404941) (lf 17985404941)) (node (lf 6912598055) (lf 1135033563021803622) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 806241099852414990) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 6493920524759159963662) (lf 1925227) (lf 1925227))) (node (node (lf 83418980732527781374738436) (lf 3195253) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015240155279) (lf 8855301932278463594524) (lf 105015240155279) (lf 105015240155279)) (node (lf 876611) (lf 882803943993278496) (lf 876611) (lf 876611)) (node (lf 1859763) (lf 6936768486617095995412) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845128286226) (lf 900827138461597726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 516119) (lf 1080959579624177710) (lf 516119) (lf 516119)) (node (lf 1745107) (lf 13960110160) (lf 1745107) (lf 1745107)) (node (lf 2072813) (lf 7674728328156437577760) (lf 2072813) (lf 2072813)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 13221666949) (lf 13221666949)) (node (lf 10625756967207516209176) (lf 900827140743299136) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103915996946589) (lf 936823494652878856) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918533) (lf 78074720927756) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 7600842271574514024582) (lf 3260747) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 10920724719606218145828) (lf 810742501127651352) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940559313576148996) (lf 9530433550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091627) (lf 6493974567954688507918) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 810742501530304542) (lf 11879702701) (lf 11879702701)) (node (lf 1925259) (lf 846775147242684452) (lf 1925259) (lf 1925259)) (node (lf 16980549845) (lf 108861583835156) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537319477275) (lf 878304193193394216) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361316282518) (lf 1080969475228827712) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 5839052823) (lf 5682236760618164142088) (lf 5839052823) (lf 5839052823)) (node (lf 139654890127552) (lf 103365099356196) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 13355786375) (lf 13355786375)) (node (lf 11208532131) (lf 1135017070347386952) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 806234502648332300) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 6936696424625011425292) (lf 15906676901) (lf 15906676901))) (node (node (lf 14027202701) (lf 3162463) (lf 14027202701) (lf 14027202701)) (node (lf 11879653513) (lf 9371657643955939688476) (lf 11879653513) (lf 11879653513)) (node (lf 8486430125394151096454) (lf 1062947928283119636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723467824) (lf 7674638246268285353998) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1253401) (lf 1080971123154092056) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 810742502201393192) (lf 434227) (lf 434227)) (node (lf 647239) (lf 891811144321777712) (lf 647239) (lf 647239)) (node (lf 2056315) (lf 96767358402586) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 107214464712756) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 1144046258291196016) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 8707529810309797806088) (lf 1794139) (lf 1794139)) (node (lf 3424519) (lf 8707746005082144538672) (lf 3424519) (lf 3424519))))) (node (node (node (node (lf 1204359) (lf 3358995) (lf 8707800060372300988486) (lf 1204359)) (node (lf 2080563215) (lf 107214061436974) (lf 2080563215) (lf 2080563215)) (node (lf 35738222026781) (lf 1080989262411497568) (lf 35738222026781) (lf 35738222026781)) (node (lf 8523620439) (lf 8707601867903835865096) (lf 8523620439) (lf 8523620439))) (node (node (lf 13490004101) (lf 3277117) (lf 13490004101) (lf 13490004101)) (node (lf 125906229502117) (lf 139651063988320) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 1112470481350590478) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175128745) (lf 103363488743436) (lf 16175128745) (lf 16175128745))) (node (node (lf 10403111059) (lf 3244397) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693858444) (lf 7084333436405832597532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027399365) (lf 1112518860668239898) (lf 14027399365) (lf 14027399365)) (node (lf 111830139851395718072385586) (lf 8707556838504631844884) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780617) (lf 1035935127148740636) (lf 10805780617) (lf 10805780617)) (node (lf 9002857885867424759972) (lf 9298023796645367906344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 13153894451) (lf 14698586323) (lf 14698586323)) (node (lf 1711436586065756220) (lf 90170691190816) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 4630618117) (lf 3293467) (lf 4630618117) (lf 4630618117)) (node (lf 1318945) (lf 1135014320561684532) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 806232303356608520) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913040483) (lf 7674737322161552801800) (lf 6913040483) (lf 6913040483))) (node (node (lf 11611119757) (lf 3162439) (lf 11611119757) (lf 11611119757)) (node (lf 15503532199) (lf 1144046259834699888) (lf 15503532199) (lf 15503532199)) (node (lf 12953526433) (lf 882803942785318926) (lf 12953526433) (lf 12953526433)) (node (lf 876643) (lf 7674512145478718750734) (lf 876643) (lf 876643))) (node (node (lf 83418980840616371656237060) (lf 3424633) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 104465417232526) (lf 9298113862040845713436) (lf 104465417232526) (lf 104465417232526)) (node (lf 1679555) (lf 936847139521822752) (lf 1679555) (lf 1679555)) (node (lf 8389599349) (lf 8707655917696434176020) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501148690) (lf 107212987695134) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515687) (lf 98967590010932) (lf 1515687) (lf 1515687)) (node (lf 14295916693) (lf 15839158380) (lf 14295916693) (lf 14295916693)) (node (lf 139104664527037) (lf 8707755003485306273824) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 1543577607) (lf 1543577607)) (node (lf 106113677910169) (lf 1026927930309902400) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 1062924286098300936) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418382426180) (lf 7674512144379207122956) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 14026924173) (lf 3211601) (lf 14026924173) (lf 14026924173)) (node (lf 10920724719606218129416) (lf 1080958478770372632) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7822338331541218279556) (lf 806234503185203220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057823917) (lf 7674566188674247294990) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1677910023) (lf 3473791) (lf 1677910023) (lf 1677910023)) (node (lf 132504104607919) (lf 963864888861179934) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906513101) (lf 936838887815667748) (lf 15906513101) (lf 15906513101)) (node (lf 16443416757) (lf 7231844337501482516506) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888187405) (lf 954870334661230632) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639449) (lf 1144024268058640456) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 6936615357632695353352) (lf 14430036119) (lf 14430036119)) (node (lf 16913400000) (lf 107763145932836) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 13356032135) (lf 3326257) (lf 13356032135) (lf 13356032135)) (node (lf 29139809902627) (lf 116561319755860) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575611) (lf 846775145632071692) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 87970325725196) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14027202721) (lf 3440993) (lf 14027202721) (lf 14027202721)) (node (lf 163834346455074) (lf 6862945485923151052828) (lf 163834346455074) (lf 163834346455074)) (node (lf 44535120453701) (lf 12013699092) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177937) (lf 7305757407988951777294) (lf 16175177937) (lf 16175177937))) (node (node (lf 18143619751945) (lf 711654507528044572) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482931) (lf 94569275064360) (lf 1482931) (lf 1482931)) (node (lf 14027448463) (lf 1112503468981616688) (lf 14027448463) (lf 14027448463)) (node (lf 8389615675) (lf 103364428267546) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638229) (lf 116561320181844) (lf 103914654638229) (lf 103914654638229)) (node (lf 4228358203) (lf 7084387489496965791790) (lf 4228358203) (lf 4228358203)) (node (lf 8255135771) (lf 6936669400828223897608) (lf 8255135771) (lf 8255135771)) (node (lf 3227913) (lf 108863462883376) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p36793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15628d2c5a90be9468e264805909c140ee1c0903aa287089c8a151a1a2ba184a8cdc483233608ea1fbc3f72306069220ac381091210528cfc9d113f60d1c4fa519d870210528cdc3c1098546661c38152a32f212c1274837906e04dc4a48820a32b12741a9517f8aee45fa8c9c67d0555244e4a0891290ff228c43f51918b3a1cea498c9310e3d463e02781f1023605528c6c0210551462e0eb8e6ca31313242949120a30f075c0f08f1c923b24744a588dea30b16a430a48238ffa02464a58822811f0244000808ea3031c142ad9180a3070f34261517fa2fe45828c0c51f0b2545fe2ae856f21a31c1486848c9928223228bec13d104b24e4412517b822206f247ac94111e945e615d833a88270e0420951778e0a164a8bac17f22a245ce1279171906e2524423516f83f245b63028612a2d7239c426c8a3109945a65e480bf165545260569148a2cf127412951658992013429384e0a2c70e541eb51618ae640828afc177029d41de2b19076a2bb1e2c209515b899e1cea8acc32b06a522764a5889ca2af0fdc2615155870e0a328a9c8671235454629990eca29f13242919120924b1574868489f924a227a408c8a3102145360ee80b6a2971704307484b924a212a8a4c0d700e2042a8a3c4c90ace014c33e84e0a28b02bc8a1c11b210145060f180b6a27f00cc05a4b6596b613c45b242ef85de02a289ec1d921d944ee1c382aaa27300cc046513783aa447c08890e2907b249441e47a98f521ed439d5135a25a02d2899c5c9029d44c625884bf07ad44be1c28383005d44b682286d0a2570b44142512985920d52893c7990da121f647d887ca1bf00fc86f5125804a00642b680c2a2470be40cc80a8a243015c2b185cf09bd447e01d81df01654476115822d07ad446e15a9026a23300ec05c90450d9d445e47d89208823159c061439f870210fc1d0839f08220154149811b005d44561bf814307e60e82881c3812205444e1389042a223022c409c81312921fea887c3c1077a08f246dc8db0a75443645a88dea21700fc884c0b5220f1624882c8111146239a881c489082143f613386128fff24e43ff50c9815a02ac87e810692af43244ab5101902a43fe4a5891ca14f429c1c750f1847e43c438290fd8a8a02ac2a680ad21f7164c2968100a1f30bcc152440b86f206a420550f786f2102a87ac3c1077a08ca879c95912ad43c611f80ab015a041a877c5fb043a06e2876c111037143ae86e80b4a1d3205445ac94b1169439e2e084dea1cb201c05950e3837243868258806a1bf02cc26a90dd9022228c45e50db918624e440b48839282220a86cc131071d22564ac88948eeb1d8c3ba50d79e4e39740ea8f1aa1ab199c39d50b1a1620e3a869c54d0a8a43462958592a19f0ddc859c745216543360cf826aa19716dc39d50b38ec60f8485950c3891e0aec1a146e181561b8282cc2d70772416442d48898916430a3f8c7f111110e3e1bb838e91d72544475483586fe113c1f7875907411fbe3b188350fde25143b950c992b224ea85cc3eb0ec642e2863d0b705b921864948860a18b02bc0568234a18702bc1c0879108314306454893f928224fa85fc18b217b42544a243a586fe0e9285dc0af125f0e0449750b985ba1dcc85bc8611252250a85ac37f07de0e82370c6e1064142ce3b9838d2163220449e50af82ce124411942398b8a055211ac235079a08e2856c5950fde23c42d950ab84a220244a58848915f1fc445748319062062a497c47f0821245649489148feb1fd4497871ea15323cc41650a7914e22064a8888091171fd444583b8a14b22a442fc94110bd243e4ac890ea147061c1dc9059105920c641889411151428639983d6a13f0fa416e818b10c224a4419509d8eba0e8a84dc52f2133067c054509789fe314a84ac7ef106940f61c0903ca1270e043b587910e750cfe3b3863f067d42461bf839e87470dfc1d1508f833602a281ec7912079423648789591059422e487895910b5422635e86d091e7256447950879b9e372c27f8dcc867f139c347433d867a0f2c19f508584ee0b1a841c8b9104f249441350818c0a072283fc38108261cac1eb439d86fe0e7283ecb01171a108c5ca507b87021e2c20b50798702104283bc2010b9e183a83ac4bd095e0f5a48fc91f116f24e445b503980a640e2447c333077221cc4a0888e89ef132c27b4875925221d2839c03d016a41c61a88809129621e281fc3f9207d219e4a488668fcf02d440587e7116e135a837c4c50cb6135a436c4c50cb6011426b47eb8fd621b2836c045098a135c835c28b20d322ec42bc8fb10ad419e3de873a90d3252c43450658192411e8238868a08700f482180b4a0c71bec3745061808a0b44280905f80c6023282ec951126122fe4a488bea0b71af4367505992b2222a82bc8671292201a82ac0690191414e06490518a6a0bfa827c807209b2524409504b929220da824c839208f252c40a5045924223ec40750438512214e40583b79272214a1d6c3ad076e1282820c7490f3d24064818900a07f1db415f83d6a07b122c20c503b89161e4420a50398ace138281bc471048a129281ac76b20670b0c34a50318bc205ac2fa502f8c7e1982816c365205702fc19242e585ea0b941eb502987b6107424f50278c7e1a3214cc28f053200ba3b8c7630ee12b961ed83e515c9) (ReplayFast.packedGroup 6 0xa4154528f8d06468a93ac2d124ea4702946c6fd23af19dc17686b482af475c1d0415182ae00640a8528ba27e46ac89c528980ba0cac939857b019149f62b486810cde49f2943c7ab0e754a160318033100e202c45f87ff116e13b48e084d709aa18fc15a868d0e9a24444698660a34f1ef43d591bd234e1cea941c22724154a063db8616a4ff15a4339866724fb46f4309860f0f56432a93dc487116149be93780b2a4f346ac0595277a0c249d68d5913ea4e72054938d1a9227d49be40587ff011525664ac8806a3b701648ed526d8ad249ae3db86e4a04f203c40387eb209a409a934c67523e1499e4a88815235202da932c7e121c9498e33a9222a4c3143c270525f80b21a0c271525da09e02e292dc7df0fba1e143e5525984b2035a92bc48b0f221f2a86ac67321a9495637c92538f6e1f7a928d05123e5493e2a586e8877324541dc524da0ae0bfa925c3b7101602e28edc5650d06476a45cc8b9104e04f2924c4c500c614043f688bd09a947b68f684d48b8f1b1436185b90b8e1cea923c6770d59491645e88110165490e26a88bf1165490637e86770dd148fe02685c9243948f645f87faa4771bb430584e2a473013c0aa5237800a0bfa91ac1970be948ce3ca8414a4634134063522f907a2064063522d8a0213b2915c815018d48a611489390399489e3cc86d2819b033482382fea44b19f4911c0530ad6476a910c27105fd487e2879038a43b149c26f521b8b52138a90cc077005d485e43486bd065620ac00882fea42b1af413887ed11b5484e35e882aa2eb47b426b5065865641948ba52118a021352437c2ff10de236a907c52f0be9483646b8910a41707a48ff520984ee00ba903c05709c548160f491c48d0b19c4342873aa407087c449419580aa0652900c3fd060547fe08d81c8a3fb00cc05951fb8ac6015c2e784e2a3f31af43fc51f780ba031a8fac05d23c147ce02e80c8a3a718a43fc51c98b0201ec06b51c58236053a8d0c6010c0619c439d51758d7a0cac180515d85e602a28a1c7910916104a891c21d21de446e00480c6a1c7146427b505980160332818c05d100e413406450298d7a0cac813c0c900160bfa4acd04d12a30cac82a494f8bf624ca4a5c05d12930cac06449418066416249cc381234124de0e991748fcf00fc3f349358ede40c2499c03b21c524c62b891c8925315c48e2490b898a474a484c0492245241e3b3911a92071d9c813468f8ece1a3a345c7670d151a363b3868c89ab131426a44d9898a136226dc4c509b5135e26284d68ee71d8c3b945d98ed217623e3c7650f8d13a626384e889df131c27744ed898e13b21c6c37707190e461bb839089d7131c27548fb88da40a247bc1e9228522c61c0915c913722c444d486591622192448c94111211fde4a087f691db250448448a3928223b23f6c8a30fd921be451886e90b3228c42c48419146210240ec8a310391d4e4a587529057252c41540139296004a428c94b10a11f8e48187e291e3240c47848cd9206233246cc9291215232e49488ca91af254449848d592a2253a469c951120d225e4a88896822f256408b406f92b201ba450c8fb1141058e49c81628fcb24e43f248c39272230a3fcc9490ff11f864a487e091a3252447b4753926e1d4a38fc9350e3d2246499871e8a77235c29d488d91aa14ea415c8d30a75207e46c853a8ff3234429d43b991220ee23f9c88d0771058e4158162822f207c08b406f8fe601ba3fbc7f700dd1f8e3fc806e80271f8c00947ed8fda004a3f4c7e900251f963f280128fc31f8400950558af241528f8c04d09c110460558410a10302bc84041cb815e072a0e3c0af038d073605781cc839f02bc0e744fb899613ea279c4cb09e5035e05680d695cb0f9c57244198702106220bc381082d1f2e3b587ca839302bc0e445a7899a169a061c0ab0185137e26484de82470e1409143a186fe0e82819c76d20651a563b6869489f3132c27c44f5899613d2327c4cf0c9d137626484dc89c7132427144e18992138213dc38304f517863b785e0a3cf13248f351218992448281cc4c9207147be2d4860ea1c7076408890e3017106561eb8195072a05328f6c8b50ff9476626291d8a3d71a4439d51d9a3b213528f4c6052295479e02c85630b9a1a1427151bd8c0646f28f2c4cb0a1a44828f1c8091029452e2b1914aa3c308740635143815a450a8efc53d0a92183a8eec6690cf21cea8edc4c90b82138a13fc27f026920264a58808a3b304bc04551d780aa0aa28eac069098e1ff440a88c10116023406380c909d6058423d82b320b1474e01f865b0fcd202640480b4a3a301cc03a83d6a0b344e404583e920b1473e3cc91cd8bee1832845d08b05ad472e48f86cea38f13fc01f91c70b15472601991c8900b228c40251c9a38a471e46f91a901654716281858a924323ec49086d4a38713242b185c100b2137a8e0c063227141761dc871f20ba2232157c2f107ad0a9e157801b054d46fe11783d6a37b180439d51bb801a06f28b0c57722c1462e17c83d69ec33d840f1918a9ec339ec0ee8f60a3731fac41f4893877222c44494839929620e28dbc3f5098546d64ae91b3927e1dc281fc5f50d6a40fc35551b18d6a1acc3228694a35f012c17982aea1cf13242b18529009a439a8d6c4c90ab6137a8d5c7fd2353252c40451a7899a)) (q (ReplayFast.packedGroup 6 0x15cc27e885d1d1a3a6a79bd20d120d3a36031803927524eac045808d1cb605dc2e28e8d116a135c26a874d273e237445f84ed09d63a762ca85b311d2243c4834e8d918213ac73bc5d30bdd2216430888499cf4c8c8ff485d807213f40c1c8090305101616b885d0cc1060e46f939e822f15cc2028fed1d1a13f46738063022e3cdc8ec8929276e1bc47f780631ae235bc01c84fd0ffa23048e0808b09da0b240c1868924ca074493f86ac880b15cc202900c9ccf1874063440589fa10142e2812500c600e408b8e770402039c3078e510c0a399c10e80c7102a205c45a87ff1186135c045808d09da13ac0b083e919d7061c8468906822f049401c880900c600e426287fd1182022c04684ed09d605841f481870ece20bc08b88eb06f61c4c1be871d0b664922673c063007202d4403880b117e1ffc276808b011a0fa4978459b8dfa494a202c039098a13f474e8ceb1cb6339c404811780c61ff4460808b011a13b4275816107d2061c15a882d1066218416b8271016a201c20287e10b36045a74ec06300724ebc9d888df11ba23848ec88b5117e1ffc74e84d709da023437e93bd8ca21a2416486aca7634ebc9d893b71d3d4eee0f793b98c0a183a9dbd1a910ed4ec6494806300721ff4460808b011a13b40c193b124ca04bc26a93b5917a204443b53b38c321fe29d8c6f11cee3a74929c4c124a5499615a84c50166437c40585ad025222dc93284d705ae40bc42ec8d310b94ebe35e8039098a4ebc8d488b5105613542fb85a9016a183c73b81ef0bf6399a9d7c06300721ff4460808b011a13b40c18e9f25e30ad4262890b25e21f9a9d6c5530c1d476601c88df11c246a445a87ff23b202ca9d5c035256d4ea63ff93a791c24e7a9d2c5b70b864a829d1c1f123fd4e86029867d05da138c18482a70296030a9ced39d273f18e42c4539d80664db29cdd37d0b114e6630281cca72f149480453958342063c1eb53938f32184a918d2310ff5480643491a90d7a20ac05a85f7000a48040e6539190d246a435e882b016e02d40d78005060510160198063101e201c40587eb117e1ffc27584ed23821014045538f84da004a202c161056a0fa40c3882d1066243c4458861080a0b5c13883030d7e1a32932c27124c94e363f2880aa71716dc95053898bf606f29c3c7b70c26154c3725385a46223729c1c81d11cd3dee18480dd01863bfc0e8931b03f23dea9c0c11124554dfe9b9885990b2248a9bec80511cd4dee0868012a6f3018c93cc03324f14dde3db860ca6eb1a0c18584e30b8e1ba29b9c27105114dc646188e0a6df23942c55045a08a02d29b6d105016921de01d80b485df413443b427b82e600bc0e6864d0582122413d83d703320bba9b3c57b26cd4dae005933aa6d31a4c1eb53678436032a9b2c8b3209a4d1a9b1c01f01514d861e083bd04754d7e14f8150a6bb1714307535b903a236a9acc0390af214048fb90e909ad4d0e3ae9342a6af135c45d88bd10ae20141449355801602329a7c50100724d3a97ec32725f94d4e3c5919ca6a341a4144488f88ea223a9a7d0610cb645d29a6c6450e754d2e027856725d54d26022865b09b54d1e0348579018d4d162ef84f4a6870a7c84852698a5249a2975c52525d54d062929120a67f0cac17e533d86564cee35e82fea673073496281c8a66f0bcc155533587c21dca999c85f05b94cc61e8833aa65f08542bc8069018e205441c9306a65b07e4302932ba64e1562994c27100254c969928136a64f184c30787570f0e1cea992c00901154c8e24481cca643205441c90eea63f23543ce531d8cda19fc39d515180ba454298dc03500ba4adc3fe87fb107241348a85319842a47da98bc5c10a1a137a915c4c700d20854009922aa62b014c2b385c10a4a137a989c5112241462e173918aa623068c0c883d6a61f1af4369530d87e60e82985c4d314bd4c26014810d05560e1c09a530782224be2982c7b70c254c0e0fa93018236073297fc559039a1e4c20952fd8426035a97dc295005d4be610b92f78bf606e213fc27f0fc149e60ef9279256d46fe11891bea5eb073411888b08bfb17f42ff85b30e3f23c438f52c9823647fc2e281cd04624b22979c2b525e3422c48352ef8aca48fa976c807209a4b32975c5c909bd45c68b88250a5d3017495f52e787fa09b4972c6bd0606415c05b52e3807e4b6405952e1a57e094496fc84b1031423e024908ea38b07d48e252dd809602a41758106a5b701fc1eb52d9900e4b5e82692bf8af64afa8a8c21522a2031a96ac111026d4b4e08d92d180924b3e2e2819b029d4b360348579257d4b2e0348579042a075492ed25d018d4b264588614a58f18540e692c5891222c2960d2c1100d4b0e0e880b6a583413495fc21b018d4af602e808aa5774a8c05952b9807e02d295bc17f0115489e3289226a0bb19d481c5053865609c48294409880a102482e412784e20a1409387e4a56b15b418b805101854ace413880ca56300fc94c52af8c0a48a48404933843a24ca934c56524d14ab68f19054a55715ec10e80caa5530a4401752a7829a1d7c0a752a5816a4a8e86e84d6a5431b14361873aa53f05340a7929d8ebe424294dc11103b243ba94cc959016945562d484d322aa054294bd1bd0e761b142ac528f8aca4a3a94ac6910d5547862bd91e0a52709e4348864ea523) (q (ReplayFast.packedGroup 6 0x156c8d1439b85520a9c13c839b0e7514ee35e84010a76207c41e87eb037a00349e4506f808a41bc45d87eb222e196c13886bd20da4f24369838707fa1e642335483893a0d5290ec0470ace4872a40c1e30171247637986bd0b1a2474367547f8072141426a547d807e1352a3dc5250b8250aa7d0cfa1120551e62ae85928daf15a42a986d70c2951de03184eca8eb46f43065473900a023aa38c799230915be2b785731eb651be2ae90d08a1719dc37344df8ab6142c26f53778f721b9a447c56926ed16d644783028b6316d438885b0a5b701f496d546d8ace137aa35c03b016644149f553b983f24ee2a34c0a307f20692a33d123100d51962be85e0a8c7174c0bb85eea8c31bc4a05503f8bea17ac0b5903f0d6a0ef405181a4a8bf0e2c587545d83ca077c7d850a38a0a01742ba8807101641343ff80c9018e0234a0e815d08f60acc1f490a2a8b707748915459832e0542a2bc05d0aea4e6e9cd808aa8ab066c2fa5453926a17aaa28c0630a02022aa27c2ed054d513616b90b70ee5512e05f8320a71f0e44440938ea89316542d9538f927a4e3aa23d1070165204e02e857523ee204ca0e544583c23d3a59ac1d527852cc603d858109e92cbe5978b3109a62cd28acc87d22b1510e28684dca88314142c45435822250d2a1fc5190d6950f62b184e2a87708540db543980aa054c01482aaa86f05fc1275435880206daa19c57927a150c61058150a85f15d42c4542d83ca02caa15c56309b950a61068150a84f1d0c3b94bbb8ad6083c06146858d0a01642714b1196222eec587841d16252eee588841f08462eeaa12c05d2462023211cc37f070a08e2a11c111007650040de542180f6438a588cb11177210a45e4541399c60e2c6a950b387020dfca094bd98f661f7a5e8c20708c92f1e8598bd9178e10745e850b3a1662f242128bbaa16710842158bb891570ddc21190b290eb21d445553ff807245d4a0e416982924ffa0b2c16902ca00baa0fc2010b9e015c0aa541d8a0a00e4045541b8aea0322888c05d2222032291cc37f070a48e2a0cc039006e3562a0bc207282b1eec3085413840e12ec3dd8462a8230744308540f91ba162a891d04b209a15ec891540d907a238aa05d1a911be162aa04c3ed02621fbaa03c4d720d20a32a02c6672379373602e80691b994aee01f92baa80705bc0175401907a203405c53ff8ebe0e8a594c38b03b62ca29fec7b30eb618429fdd0f30eca11f49da8719111542962378347056642929fcc57501954fde886858aa7eb010c26a53f38b16010c9e253f18e8a4cd24a6c89512994fbe29785f2a7db00fc87584d4a7d715c42c553e980ba02329f3c07d09ed4f9602a814c8fcf13143f350e9a1d241529b7c35322fe21f49b753e3a6424aaa9f0d1d101514f7e2f084f189e217d29eec6f30b19446e88d81b8a7b7202c45b84d527b316a4308461780d213b2308c6110a82185a98dc1d326354f5e0ea80b6a7ab412c0db512da25a02e29e9c1ef21014f4603484eaa79f1b2c26b53cda20a16329e5c80f103602d400080c6a7931af418153c780c613aa9e2d10d09a94f0e01f80b2a2a305fc0e98111026e2084826904b22a14f0600a801f0c0a07e40e690810186184c2448447116142961f190a48ddf1d043b846e78dce150c37750a585ba429425253bf82ba090c0c547898f0e1e242ac53b784ba034c11d53b588fa1f1a9d8c01500420ab29d7c4ff0b114e9e2b582050c1d4e5e26285050fcd4e3e3a28772a7171e0487b519d88fe46729adc7790f8d4cce3a483e5085643623f7c7430fde061a997c47309414bce23884a0a3e3156c8f852f188b64452940c759222910560e08414a4cb11c4924c3e70ee6402e86084a08a6b14d4470858a9fdf1bcc4944fed8aea162c9c180c89fab1bec7d7c55f0b25388e10e85fb26b6031a42ec80b235222dc837885d09ad385e8de87ab0c19372601e80b483074dc4494411789fa403c9cb81171c62388c0c18e231b9200c402180451bde385c1058e0d8612030a6e4ce231c1a37227bdd33312a5383645b88e10ae203cc9cf8e0c9b9303cc70684d70ca2372470b906f1fde38ca6e4c0510612030c06e81d103f2082c6ef8dff265e37ba6b8c4910f95060e27e8e311b92060c71986fd007e35c47068f7b117a204488f80b31bde07442e292809ef700fc27e84d709aa19442d48d8fa6ee154c9354d7189fa38c46e481830b3638ca0c1c03f201e15c435e8d71030638326b8c03f098a35c42d485c509aa4ed46f74d71816a201c3fc85f70c1e07bc2fd8dfe822f045c2b984fd1ae23fb47d78d8d1b1e00e47bd8fd52492402c18886fd1fde19cc33391bd0f6e1bac9c5860c9fdf1bf47f75249a49241ba7bdc05106123dec061820b1e893ebe7f680f31f5d494e2fb9392a41b183c30b85f70f321fe448d86d09ae313f46b8920d249322dc9d3520d80c600e426b84d50e9a4e7c46e88e1117e1ffc27684eb27563a740464fef86221edc3774fa184e60adc17f4d7180c6131427e920d1ade35c47d0820524a622cc45b88bf11c213ac2c489290de249247f7927f270d494e01c84d50b52183c30b85f724a61edc7f752538072135c26286bd20de20ac42e52498d7a4eca906c0f31f654766138908d84ea09cc2024e8da71e0aa242ec0630ffa2304045808d09da0fa49794117822e) (ReplayFast.packedGroup 6 0x45946de856901de324c01e95331b220de41bd837710ae1fac450828b0606194435b837906ee1bf437287990866078ca9ac0f91a914596a948d8301de324c01e837b06ee54d440788570516194432d8d9f0ac64592a9ad5291b0603bc6e48c92aa6754a46c180ef19260de41bd830f060e36f46b493c9007a54c63f5950ea3e3148c8f8552f8ace4592895c37b06ee44aaa96c069098e0df41bd94eaaa570dec1bb803d0509549e1bc837703c6549aa94d33f0fd6203ca9480012a5602d4649552b86564cfc3f5881b2a520174633952b019603b410d8d48aa5754a402e8c6700024cfc3f5880f0aea02d46da80f1192554a699f87eb103615ec4a45527893a10c299fc37906f64cfaa92c0632839548e2b8850328ed54862be949caa3f18140fd861483db07b42068229038d547698880a8a59f066c967551b807e2022a8cc57d09e954569cf9511a81a4c1aa82c4ff10d940a646e904d11be21a481454f3876e21aaa74d21311bd536e23d82b302ba25029d1c141005d4e7e2b9939ea2c728d48b1515b899a456a963c56b0416046c30292c727454c1e0e99306a9a70c5c37652d583a64b529e8c03705a2525a9dcc8d90cc5468e290867d23454d4632884dca62f18140f7914aa503014c94052e18cea51ea940c5650a4219d4270525f8aca497a919c563262d482645988bd116e413440288e1019202341a4858aa36715ac9dc41c5838a48ca864d35109ad4316168805d006e2aaa857c50127a1414e02985c128d92c7628f9120962715ec0634aaf809e030a555c08d154f1fec82687fd10d2414a551c32b20a22522548c21b25c1111e223927a950b15b40614a5d88362c3c1ce83a507de1d6458984211639292e08d81c6946b132c03f920894071d3c1c749e38ebe0524986499b8286534a4bac2b7120522263a086e187d61dca0d4c1a914050d9e1f69426835306a420d86e114ba2a9c444895d127e256c4f183672a21256e1f58774911302bc4448aab0352106c83d94e914951b864448aab0352106c4ad836b0dc1256e4448aab0352106c057907b1496107451a841f13364a044ba8a91049a0f941b389e312b62abc23c8aa3069a129445290f32a09256e0578889155606a420d907b14961f3c3e68a5d15222a9c551841f08da10744ad83e71336280c51a894725020d9c457897513c609341a684a4938322a449f877483532a140d48a5d218a292c4e091b2950b2a144448aab0156536c5014a85835229741a290af138322a449f895b954e10f61f38774835306a42608a848353222455587cf155e10f452584790fa653a44ad88972716432413082670352270221ec0af087a41eaa74c88915561f3c55784790f021f1a8d9c46d152246cca8a84a0a3672224555824b1336117450150c591122aaca798a02a15f02bc4448aab20f6292c2369515093d2a164448aab0f9e43145488aaf0c4e2702444caa70e7e2224a8c91b312a522262ab87990a8a2a148578a5d0fa21b944448a4b0156106c2128427140628d44cd8321098253a2a8cca85154e1cfc4448a4b2a2f1dfc3cf50af950a2224525842108da2a448578975049a492455350af95222a144448a4b08da108405780ad154e492411f8245215e2702a8ac3e7154d2a1654287990fb12a1655780af015a2a44313861f13822a14241951382e608f2a88d3f1146920c60ae83e510624bcaa87c80f01694cd63a29334aa1b021c16e550b8832121c1b955098e7e1dcaa83c74b071d54163c0846d0f8d540e3a2838caa030fbca7fc759212124b6457892ca9fb050c10854fb912a43daa7cc167046506a60d4899aa9ef1dfc87b54f5890e106299ad0c1266953ce057844720f546ee433904b06020bf429c91baa9e31dcca77c79f11aa24f2a76c03f016a43749a4485390a60a2a924c73f249153ae9c680b4a2671eec3094017802e009489954e98aaa151405780ab0422052c30654e187e21d7414e83a2a9bf537c0dc5251900e413440787eb24a1057e0af94e0a9cf116430a54e583ba100405c8433113f227c40654e384e20a12a70c15d297e537e29980c686cf155c2a280ab07e20a5c18d832321220d9c3ae87590dc953763af814b2169536e3db8320a9b31c04a6a54d78ffe0222a69c0af0156534c10854d58f861baaa69c1430aaa15141f9820707424a043af860ca9a317142f652cf80924d8c96754cf8b8a17d2a66c0cb05de0d4aa65c35107c60d4aa64c20f25bd531e0fc80c2a98b16742f054c385c653063499084a97f044c0ae81b8a97b01ec017540f92924134a0754bb82224c8249bc1db042a12740bf8936a3eb15ec8fa54b9865652d64a482ef06a14b7e02894b4926f24dc12792df23ed52de118811b25fd52d618980c2a9670fe417d54b18f4e1ceaa4bc0630a06525aa57c3d105f5525ea4b8928a95b02d48d488df291d52ae1f9839ca953000c97c54a788020c0aa52c111012220e444e8135036e090421854a38032030aa50c551005d48c6918808aa31b00548c6549f8afa145ca4ec07709ed526e0bb808ea93315d402e858b292f4df404650718a0624a49be91c0844b41c405b411f823e08940e4549587e20e72a49c2e104ee0a92a48c5730b19523e2b9858aa91b0de423b8892a9170ad4347c63f0d1d522610d9424a90f174c2f654858abe1f0c10386ed0c261a0433791bca347)))) (q (q (ReplayFast.packedGroup 6 0xb4152550186fa0de401f81d5280206da13dc6fd04f553ae1c982a6a9bb14f42a586eca9ab151c01754c98eba4242a49c5b70c2952063b7817307ad46163b686ac84f7039c6a4827b0cee0c163db86e684f709ec6c881e3290235a213dc30504f619dc17686e7054e113c1b9427b860a46142b487c322fa1b9c2a585530ca2035c02d827aa30b084c3e186e70ca2461425c846524ae1f5a8c2c37d06f200fc0e881fb0166203c4038857209606dc8a78d06860b0c9c1bc837b0ad245f435b85530f721b9c3289185060952260718cd2a90300fc059880f11420de41bb90b9086619443cc86e6a7030e6415350c9808a4322711c57b1c4548ae2bc9380906315e49154241848220c2a38c57b29114f062b593c0a7ff14149ff49338bf624caa11c1d928454e1e2b493868fdf0fb43f752658e7e4992895c037225542be2bc90aea85b010ca16546d8e821dcaa1dc0332901454601a9150a743159c9d053b7891a4edaa15c3e12a054e2e02594928c2f15e430b52eb80ae4baa23cc4792715472e8e584d6a79715aca64538d889a537299fc44f2a014c66029946c82d30fcc0b452f18eb24bc2669c1ab19a54bbe2a586eaa30b00fc43587eb116e203c26d93c303a2461213dc03f098a0df41bd87e104f622cc0e8918509b54ade187917ca4971bf49bb5241a09206fa917d10d0b1545f62b494d4a2cb1f843fd808c82af055c1535057816a415c181510da21a135a86fc52f0d6942e601f85369b7b1adc6d5c37906f60c0a67ec1f525a5319e0ea81dd1a652f762b48bdc985718140f7861297bb18143e18612905300fc1be837710524f0a5e5c43328e204f24b0c57d28f1207e46f939e8fdb1f0ca8f45af8fd64f2229bc0b5101e215c8a744df8fca205a13dc37d06f600fc9c693c2835706ac6da85371b3e131426f8c93007e0df41bd827b2786201c3f0805d18ce203c3f580fd267e360a13dc5af19fa137c64985371b3e00fc262837d06f606ac6da94eb03a2137c6498c2b06ea016c034805d1b56319c2be85172a4209ec69081d501f6352213dc4f50092132c057811b0c0a09ec84045af89be324c29b8d9f007e13140d58db506fa0dec0ef8d49016a201c3f0805d01f6319a29bc53721ce319a29bc1ab1b6a14dc58e8cfc8a6f017426f8c9306fa0de429b85f70c0a34840ec81bd0af60874917453789be324c01981ab1b6a452c0e885c10a3e470ca158d690ca2492c8a741ab89be324c0d591a910ee02d489f8cfd007e319c8c48d9e83571fb46c185750a6e237c0d585af1b3e1414633881f0b1a18e4a9a481f9b06319c17b83b10e26161c5f690b916fd16be3f68d830a6e207c268871d074e1c4c3838bf30eea24f447585c10b5e2f8a40fc1ab09fa23e43f685750a6e0ddc2c3881f0ba625842fb947b0b82158c8a586790c1a2efc97885f492c3360c29b83a70e320ebc31886330f8e086c4b08d49115e13042528bd4903f17042f541ab8a6e0e9c38c83af06f206ac6cf852517962f743ba893b21e61f1c92b8bde8357237c0d58dbd0aea137c649858b0de21fb46c1803f12161f9ca968d690ca236ac176943e8357137c649857506f20dec86f86b70aa60c0c3f5880f279621dc05a80b7042633f400381d123fe207c0d58d20a1bf45f43f68d8309be324c29b90df0ad245928bec7ed0dfa360a8b2c80f10ae1ba4328914f248235a28a7c37b06ee00f414547ed8fda203c3f5933e8fdb1fb46de90df89be324c43b8cfd09be324c05a913f007e319c9778d9e905345f44054821898a437a3f6c4df192615d41bc933f20ca1fac000950e8a6315d4262837d06f6017428280390b161fb447344df8a6e137c67e804f243e137c1058cfc89bf137c01a804318ce439c6cf44df89be36d42ba837d06f214c40e8882103f208146908d49042a48bc0db48218a622084424805d18ce011c0e8914f1b06137c6da8537177607e41028d911a42352424e82150c72094a410c53103a20df41bc883903f20814690943b1a9114c629b853100ba319c023921e8a63137c6da85370822367c2628575229e360c1be837b0fca205c4a444dfa29e360c29b837d06f603c42b08c6700ba00d426f84110186367c07a8051098a35246b487e102fe0b443fd808889bf03c4633803500ba453c6c1837d06f20ddc0e89165098a14c42638d9f1b56014c26f80f50b52352409e915102fe20a441088271a422284826880103ee03240448d91068e10c28a7d14f01ee36d28a7c537229e4adc67e820b0822367c077803918cd4ade01a92b6a29f453c02e92b6a29f453c95bc0ef18cd453e2ba953319fa4adc0e880f31a92453c410904d263207e4690516586fa0dec3f0882122c94adea998cfd0a6e0df41bd84111b3e131428287e10ff64adc0798d488823014c20855338a6e54a6027820b243f15ac061516583a2453c1028d48a29f0df41bb817f026914de1be837906f60ddca948d83229e319c02e853719260c241888d691b7a00dc9e4886b076e1f9414584c5098e19446cf921f1b5514de1be837906f600cc05a880f100e1fac3f08537060545160fa9144a29f54a46c1837906f603bc64995331b2245946b4830b1b7a4f243f5880f2a6e36d405a8877007e33f48a78d9eaa6f203c2ba80b7279621dc8a681d1042633f48a28d20a2cb54a46c180ef192600f4a8795291b06) (ReplayFast.packedGroup 6 0x46c97a91fe8cdf44349cf45378ae610ce2fd87f8876705dc164808e876305fc9d5800902690ebe37e850a86f30ba4a7543778bf6085c0dd427b86fe0e042334223870a0e040e641e78f6e45b2037c06f19a506ae27f858a80df01bc01f80b5101e22840d580e903ce3644a938d4883cf0de40d590570a72088c01f80b5100e412c1be84c506f61f8402d806f0afe203c3f582fd064e035c10981bf01ca215c18a81e7187244ac68341e7a1d601ba0d5c03f06f6088c05a880f11421fac03781ab0e320ec41d7871306f20ddc36481e707660bf46c8833310e203ac46a827b1a590ece111806f03ce03fc41441e7861e360a037c06f03ce1edc01f80b5100e412c40788a10ad20df41bc90570a723644a938d49185634840ee81bc874f13fc9f541e78f6e01bc0f388290ad2088c185803f016a203c3f5885706f20dec18186b71ad21bf48a786510dc9079e01f80b506f6203c45087eb00de15a40d583b1075e0de436482fd066621cc43888d5074e1edc0f343a78e321c4c1bc83771a7a403c13dc1e30f3610ca0f3c8a3007e02d4262837b06fa201c3f0871d07660e9c1d887130e360ddc05881e70b5218343088605042204942d941e7807e02d440588b7101e215c9f6947f09b613fc3f18863121a0b74142866080df09ec10387c304460c5420d856903560df41bc837b007e02d440788070fd6412c82b82fd0a720dd46da806f037a3482037c03f098a0dec1be80b5100e1f8411f83b3074e0ec49ed850509fe1fdc0378843105a062c621803f016a4f6c19384c506f60df440387e100b6202c412904b06f20ddc85c84d30276079c0df86130426152406b427b86fa0de401f80b5100e412c82b853904f606f4690837583f62f7213dc379044600fc05a880f0fd60dec2b487c305fa0c9c13d90570d6e14e4262837d100e1f8402d91a911be412c42b831506ee07445ee853706ea1bc41a486e5050a54f40ea8d268a6f34f40ea8d1886eb0df41bc86130a92035c10981bf2922340a13dc7c304460c5418781ab1af6354413d820707660e9c1be83b106f600fc26280b527b6203c403850509fe215c3f087e32a56218c16e427b84460c3c3e1856919c1088e13d82230356157c6118375007e522405a880b116e1edc37686512172136c65785a90d0219bca3a427b84f606ac111889f197614dc1be8379007e02d4403904b0ad22b4465081dd27112b4601f80b51016209440788a1016207bc3028bcb19362b440824bcb86fa0de41bb81e517952b460f792d2913f14dc0d5822318460dd41bd8377007e15a43e18207113e332430986110aa616a4a4286ed195e1944568489f844606ac29b87c3040e00fc44f8c2f0a0a4f6c05a489f844606ac29b87c30ad2081c44f8ca10bf615cc1be837906f600fc26280b52846201c9ed8c9b0fc21fe427e81930092016c35b80a922fa1a94376489f840e45b229bc1ab044632a413d8cb50a6e227c65d4537807e14da44fc5690356088c1be8379007e1f0c44f8ca103aa02cc403904b2a7d227ea8f85a90b8a54dc64d48458172227c2184223844603a4111855f06ea0de41bb803f108a30946b686512172319c059880f1016228445b8d5509b61a0433785a919ba549c2198c271a671e64a3a4cdd8ca242e4aa14c678abe07446338dbd1a66340c0f28605259233726dec6512172078caa14d6d84461bfca964c25908a088c13d803f1ada34b40f18c25016535566aa95271a4d309640787eb1b7a4a0c2af9062908b088c2af803f108a19443e190b921d65404340866f2a6a02cc403880b209622dc26d85a92a761f0c2af8375184a51d2a9dc5a906fa0de48e681bcaa6b43ac69081d51a91540669395011a0d43ae3e1855f20d707ec8b64ad1a0d6136a422c2230f721bec3734223aa6a1944aa090eb2a7608fca9a865103561c741d983a706fa0ec41d7871306f60ddc01f84c521721f9c28284ff2a8602d4403880b0fc2209445b87f700de136c422882d11d2062c111953d03ba04d42d94223847e069c113822316ae2b443ae81972619310e0708c42aa7754d4875865104f600fc94190b92a8602d440788a12a75550e33b8d54a1d754d432890eb2a8342e433b8d5ea1d719440d5871d07660df41d8871306f20dec01f84c5217243ac95c88071016412c3f088b709b6135c28284ff00de54f447485b303b254fe0de853920ad54f633b8d06a1d719443e18569007e547c2d48d0ba1d6136a670cd2d19c2342ca80c2172a013386a8f85a90b8a3382a9dd5270cee349a941c651217219dc6a848298ad20df41bc803f1ada20a468581dd0166203c40387eb209606f429c8daa9053069c0f78605250607948f78828aa7316a444754918c72524282bc37906f600fc82b4ce199c234b4a9bc1df105154d637c952caa6715042a986ecaa6318e42b993cca507342c9418ce0aa5b0de41bd803f0ad21ba435b9056a96f02b48a281f5296d14dea93889f016909ee37e827b0356522429b8cc90abe1ba432890b90cee32baa44c03f0d6e54c46d54537835609ec29b8cbb291230bc611837d06ea0dec01f84c50a0a0c1432884d7257642e445981d103c607940ee8caf0fc232a464d8ca100aa018c302811b228a02bc08f8cc3032b08a451a81948a6f09ec0d5803f2496194433b8537195d54869e680b2aa1f176c39d5503803a)) (q (ReplayFast.packedGroup 6 0x13542d49307236637eaa24d39f1c3e011446f88b509aa135c32e865511ba234426295110ae616a46fb90b91c0e547436085a91bee42e47038c6318be18e4681871f8b2a1c7ca24551d98c6317c2fe882aaa23387c02288df116a13542d4889d1072544470f81251c660c7424e81e1071610c42008a5d03f2381aa88d30705c6381aa75ce49273e15cc9e588df116a21a4a7585a927ea135400293c91c6a37e41fe8401184e3822a75c6bd11be131441585f70de61af446f90ff0da21e64a7555018ad6082c30a54eb8ad61832980c1290fc107c60f89300a9cf14d474554219112463e48a89428a6b1bcc29a502f8386042a648c5812841245e03180391252525c46f88dd11c20b3445a88bf0ffe135426b9477278e4eac3a68903289223c448b4c798e9a24168178903121e24120e1c1c3231e03640e18623192231f44398c8b0ae21bcc0d588df116a21b463c90ff0eda416c32882f30a5e1ac20e1c0d9038543b68768fe8a98f17ec29d4ad59a3222ea0ccc19915a943b643690ed1175070e0e18eaea96f115c155515d809614bc8ae41c381b2070a998c3cd2661248649088baa913219c99d54858906114426154758856433aa14d0b705b54e261bf838305554dfe2f4860ca6ef17ec66e5369852e0fc422b839ca65b15c4811530391c24e7a2ebc6f121bd070e0e18eb082c7043c03581790bae058a97ac65b008a19ba3bec52f211d070e74b862303861df497a41f383e6073297ac5710de606ac46f88b525e94bee15482ab07320c823bec77d1cfd3e86155865120b51df637981c30ae206ac46f90ff20b6194c32b86510d7a1b44262882b11ce213446e88bf116a21a441c82f300e2188c297908f0d621a242748e61192e324c31493f50c721df256ac39527c923a6297951c83872b54756416d82da070a448c21725911df63be859711ae22443fa8911113223a47d085b309da002c99d93c906524c1c87b92c783c2459a56ac0d915a9472e35e922095ab2b54758453590da011432d88b70a6a472a56ad2c70c462b5497ac86d1d154b1e06c92c692131474484936909ed4b1e9638e96a5df121c19d52c7a58e3ac2969c39928514b260eb9166a2c702b40fa914502360554117823122c54b1e3798623258e2394a4752c78de6445c2658c250096146c2c0807109ee1af4368879905e61a4c0549297a6224a468b691c9090612443ec516d891e12043ec46238c4645b44399283a50631742808da6a507141427f8c5490e71604439516d8c4645b48c7c0d9191d45b63b7876d09fa01c427c84ff01b2322a8b4c65b26fe416a8a9c6f106a943b602290638cb6346688b86bd1a32416a6b4c1d321d934663f5885726e60d249104ad59d2e22dc47086f3292239fa311c4d1015a188c1e483bb078e1ca439b8d191b6632346be8d3f01b231642808da5099601ec8978051009e358434382fb19e20694168865b02fe2b5268cc50509fe31a468c80d91911346603880ad099644bc0238c948c47188c68c8d6920c5453e35e937310b32164369512b855e2f72886d01f0a02391286ec7990c2142e68c781f10ad61814a9494e7258d418e81085011c8d415e006813c9b7b17149e592c69b23007c0fc80cf210132a665487a70f66432c8d94d8f8b8a4b1a6bdc56b298d35b62d491b29ad303646b44d078d7a341a6b4cd191d5d0b8e0fd9414855f0b8c1574d079a0e32d268cc4ff0a0a188c68c8e429aab07e46a8c6050c29346606c8d189a7b10cc46e4d279eae3f047c68d21aa22524268cc4ff0c463ab2657c6bd0a6d2f860f082568c472f8465786230215341e8a992208c47188c812483782fe4c1c0e98111106d340e10b85fb0c65188e311900299bb075c29d4cc9893a10045ff4897a1ee225c3f9462389fa160403d84f70d261a4427a84cb1f8a177c2ed86230de2337468180d706761204243848f1991340e7e282370912120c2488cc99a061f5c3d4900e96c3046c0f8814e8c47391c01c86bd0c463fa4168865b26fe32d2311cfc5199233747c882171a0e035c19d8481090e123c681900f06262dac3118b609a0f3f1411b84890906340c9e5900e9a073e4424e81d715a245a266ec0ad19b9332626280ad1991338630281ca99931af46648f9119bb15ac9964cc98bf610cc46d891b10821b4498387991eb6171465dc20b0c2132be5f080d91d5d2f865f08cae996b196c3674caf8a0a042c716850509fa39242c0807b09ee1a4426286f31c2a1af4a4888df11ba43fc29b86d11c121e64654c56b03f230e25f0c0d917c23a5c7588e7f0cb615cc31c891c97c3036474b80d91d62036474584fd0b0201ec27a804b05e602a406c8be1064239fc2f284c50d7a1bcca4888df11ba43fc29b86d10f3239c40fd861097c3179473f85730c7224742698be09937120c26141c38912070c11b4c679872183c3e091bc988730e43d991bc9873184c30885c3237930be30294b6984f18149814c25815a01c4025912e98470a8c97d4bdd80324a425e5c37f07060ab2174c2e9072a0a9a568c4011f21228e25b8468913f15042a986ea90e71db43b7807b09f521c611381ca8daf15a437386d70dd9218e0ee81e51bd5210e05c90dd09a920a618793768fef4db42c547e38eda13ea3cdcd4b1a9e4c4238ec569252d1c6e2b486e50aa6183238cc5691b1d1c4e29e92ee8d03) (q (ReplayFast.packedGroup 6 0x14147214cbb83721fbc282803f016a46a446f8cbb2922385265dc1b9007e32ec05a880b116e203c88b87ef09fa01c4a8e858109ea13dca9f94bf0d26176c2ef88731f3e352c32d93490daa16a49ef8799252d54fea8e84cb184a1fbc27e858100e213dc43981b9007e32ec05a880f222e1a4c8ae93112a6f42243cc9290a2c7066c8b1551d83721fbc27f8fc1297f00fca4dd53101694cb60cd94ce997706e401f80b52352237c65d4f33833617149ef4cbba9223f1a3f7c1b92abe1fbcaac86f11c5a00fc9cb80b527da194440585a90ffe0ecc28c954516363ffa1d9c5f507661ad258dc03f016a4fb4403880b0b5232ea564c57110b91fbe0dc87ef0de6546a52ec2070c211fbe0dc955f2aba4cb43f7807b0b0239247f5954321c614646e484f510164fb42ef85db0ffe16a4a4d93de8fdf00fc3f780b5101e201c4058857117e1ffc45b953728fa135c0bb85a90e9a5474a9f913900160a141c381311e6623de10081508fdf546c01f80b11c3e3724407880727da215c450904b0b52505c71983250fde07740f28e0711ee37da3f7c5a9282e38cc11f8a5d1bee065c10088f715922c6c70387ef0bf652fa52ece1f04e204941c58285069a10c42008a5d03de381a9f5d3eb220a3722996d55d03724cb403d858110e6546c3788dbf21c6146434984f50bbe559e89887df0fba1e143e58d71091e4722996c27d0372557c9965565897640baab1c3ef07ad4cb601f932d2046392494280b4aac34e7c709555f81c206e4aaf803f2aae3eaaaafc1b9007e5554aaec1b91f8e556e2b99550aab306e4a8dd48f2a36237aaabc81f0169555637994acaaa7174c2f5481fa352207aaa8c6392215553e9b693eaaa9b1844aa5c5a9269155260f7826aaa8f065c0e1c1fd029906e60dc80db03863abaa31d463278d55162b88ffeaa0317dc9d354e78b5217ba9ecc5a9274e17dc90941c38372036c0e1512b852e054273bc79927b1070e0dc81c30a0a03846e941c383863a5a735c201029d070e0e181b91d6244ac2b9805b00f61bcc2c588e10ffe50740bb88df116a51fc2d488dd117e131473b8e6aa257539c2b986f30b16551401c88df116a135c328947f0b52326464a95011ce2089c0f78605023e21c49e98611090e111c895550191be1314a8055458de655142c54cbb8ffe22fc65d554591be22d4a3f85a92a8a1314a808e70aa8b089c0f791df01ad39ae87f8e6b211207bc86e4e6b9cd654062fd92129cef39dc9e350e38b02438aa75c177272714642fa5325a9d2162a8e7c22727a5070e0e18dd2a2bf152429e89e325e2183289dc9e307421d64308502f8f761f7a48bc7310f95188e30894ff02a1070e07081b98c46070c48b81b9205d43b635e9393210506e60dc9002a107135c48f86d28bff09b489d45338a6617fc79b84ec837306e47e2480183ae473a0dcd02521da420c72393cb03721ff4400884b007222d426a85a91072403c24e804f041636f47c8821703ae457c97c41b99c8e420c9e5900f009e00e42e2820b1b7a3e4424e82170bf6075c992817702a2053c1c3810d037220fc45090dd0869420e723902529d6420a6b6c8b51ad9420e01c90830ffa20e445a84d50b523d6c98391b31f21420e8418f5a9adb35b426a5325842e022c1278009109220e497c5083a01e127401c817f03c245cc7c891b30b5213548419324a9d74b4c9e58fe8a2bf093c086915ea39f22444248839239d45ce10b9173260d04de0f08136a6ab1a6427d52d3807221b432d82d1117a43244029354a2c71714969508b80aa458a48bc1c30c4640bc2b9891729d6422c7d5939f11be22d44368fd0a7ef4fdc436508b922e3eac9cf89171c5a2374468827d21163ffc03d85810c7236146c3851909ea13dc2e986911a0632a47bb508b8072237c45a84d711c21ffc46e88bf00c651dca92808d030b241c15a8185211553ae48b9004a8c716a4a31544983ae473e2008376922f245ca7585732892245c2b588df116a51fc2d490ff0de6131484491cf2425245e48b8fc6a863082c30751278de21f7248bc917273d349e8939500922f245c693944928624e7aaa1c2d11fd554fe16882cd1fc624142b89476aa6f549404782d11fc550c646f88b528fe16a447087ff10a200e47f582d104e20a14047838702ee05fca188f5caa3b54747f14f339e6641847aa54118de6520a693cd27273d473613c864e9a4f54dc48bc917289132ee9e394632a49245e37988df21fe42243cc88b528fe16a4473884d11c21ffc434856b122e349c65d86f321fe42243cc86bd116a51fc2d484c50ade47344154d2782fe4eac047800b26760c9c1a394112391245e37988df21fe42243cc86bd116a51fc2d4856b098a45fca9f882b0bee245c30a81f91a4d55062e98d02aa7f43fc35e908910561e642fb9500922f15c448b553d8f324222a08c2132822093aa9bd39f2892237c45a947f0b52239c42688392a7a4f2c31c9537217240444488f92aa7b4c1c8d98f92aa770b2415555379e8e22448d98f1eaa6b16a4a1c552d8802075c59555278f661832a8ec57100c651dc04682cd12095126a248e14aa232f0c8678bf2a9d71bcca475449a9d6512429a939f2a2237b429a939f11ba237c45a8869098a1af4a9385a909aa00149e483fd184e5472a93d0b92a3b14dc6fd5511808614d446f8839116a) (ReplayFast.packedGroup 6 0x9aa89ec6b50d661914343512789fa1c1c17687df0d6a1e64328930ea23b1c1c3ef8799261e194432d86b505da3bb2277c03f016a1f9c9f6865109de44726d7c61d0ff113be40587ff007e0174045808d0b52242c07f8707068a13ba278c21304d513be164817700ba201c45f85ef0d5a174c34484ef09e2017440587ff100e41348108575018e47cc6698daf29b52b2601f8ac8a23b242c77887e70ca21c1c17686b505da1f9c328803f016a201c45f80ff0e0e146435686891e2a548c78850e3880207748dd90e4a197170c8654843807e183430985a903a2210a831c7050d69407e38283b29f6315748bb4d5183ea35426dcc1d9016536d601f84d728fa1944a9a4ad19f86196c7cd489783ea1842317c20d0c2108b60ee81d51f6106f61069414837315dc42e413b845a04ec80141a38336457209dc13b037200fc89e80b5101e1fac43e9117250a06f4439858100f6068c11680b11c8e438c28c86931eb613d42ef8897064e18bc1a88ad105a23fa2568c6bd15a118be6db86f122621f74247862e95a30c9c1a886cf0592194402a92fb04da0bfa44bc1971b6e00fc05a880b116e203c42b858100f6472492c8ad1112e3fa2568d2d326920b448aa4897832e21cc88e83950c4b17140a8413ba27a06e401f80b5101608b40d181bd250a391c41287ff101e01ec8718693203e472431281a7027518be6db86f12262496a09dc3271b6a36e43f5887d222e418c19d86bd05fe0c04235848f0902002c0068273224e1b3c3688353299618bc32b877f084205ec87b808b1132134c441838d027518be368835329961dfc21088968c4b00fc05a88071f2207642fd894f28463e44262833b15a21af4247900f086618bc31282071695407e1098227129e3e42675c1ef19c120be0cb94ce890f171430841bd845a408494b9285047e121c116934f037a33ac7f445338b2a0584204c187105e23ac2d941bd890e06e494b85010fce194c32b803f016a202c3ff910d059a0b549a79285100e08b47f481b90a024fb42d4803f00c6022c88688bf209608b405884c51eb642b42d5812902f604bc1368db51b721944164901f0032473c7c884090a6606f2973c2010c214a5e11681a31c8d4a160dc81a30162042a8e0d2791eb545260cb82010c2209ac99f8150823304642f04ceb837200fc05a880b0ffe201c45f8055024a02c4262850100c644343f3808b05920b5432892fb04da45fc3f084ed02b633aa735c1970b8a39aa886c501238142b6980808aa03f0aa4155832108b22972486c6890fdf15dca3b4487834608b40dc910d090e391230dc63f0e9a1984856890c890f407c93b803f016a15dc94241a381c208b47e2822d037200fc89e80b5101e1fbc30d85810a3601c40dc822d227a45240cd81a302ee13dc34988730996012c1798c2511d200fc05a880b104a201c825869310e63d6c9838f91237e18148e48487091e12040e793090d2e1f728a4c03f016a203c038915d0fdd255e0ea940112ad186e1168fc5037244f4116803f016a203c3f781b9007e08b489e80b5100e202c45b861b252e066c297904b00e202b402582f32292194426d85a91eb6077c9838f910c0a17ac49a84cd0b4a00bc97381cea29305dc05a880b104a02c435891491eb64c260ef9308a29302b49ef8695206609dc8a453df899e09e40175297837201c4116915d007e02d440787ef8fde34647f447ef8cb63fa230dc1b9007e02d4406884b101622dc403904b045a084c30d817703364a5c26d85a91eb6077c983824f0fde3e4294bc22d227a186c32d8fe9033606e4116929703be3d6a94bc071037200fc05a880d1096084c0bb81910336202c412822d015a093c24a849d201e4f7c11892971eb54f7e11b84910f761f6297cc37f02a5186e297861a8fdf12743f75149a9aa452294bc65100960bcc9c482f3009605dc29786510d624c243b6931104ee0aac154802f070e115c4c984d3027d489e6b08d65231544f611690249e6717842f54cbb8c0a073a4abc1d525f11fbe171900e845b1fbc282822d1c5a03841168fab03721fbc11684fd12ae401495c91a911be202c45b880711a2203c88b85730b0201c427a85db0bbe174c27b80b10c72524468186f11eee3ccc7a08cbb1fa24d242d485f505c6068c7f88325073a40fe1c58bbe997736142c0807109ee1a4c439915d05e61af498886b5244e4a424abc22d0fde13fc7ff422d8fde141411686f31c9203844ab87ef09fa08b437986f1037200fc05a880b116e32ec2c0807109ee1a4c3488dbf09ea176c2ef887309a244f49ef819b26224a4481f916d8eaa1a1a89ec58100e213dc3488dbf09ea176c2ef8873007e16a426d86510d6a170c8c5873b0f4e4a4265dc58100e213dc34986911b7e13d42ed887322ba0bcc98886b5252219eca584957845a1bcc3f784ff204518de3ba89570f8d186e9f785f502e65312116c1b90fde141427e803f1976038494b951d016a203c403880b2352445c45b88df0ae608b430d83271a0e388230dd1c904ba38848d29348845b160403d84f70d261a4427a85db0bbe174c439858d045a31a430d95372729186e2fa85c30e761e9c8b6833a845b234482588732392084c116822704ba098431b861b18d2382488e82af227a0fec1ca8df88c6f18dc2fd8e08aa3b03842828e48a52f1fbc27f8cbb01c2))))) (q (q (q (ReplayFast.packedGroup 6 0x482c78094c1007e02d440588b727da16a402a8201032e121c6da92050f320e1ca728ed080cb529c03283ff02a31c240be803f016a201ca1f81d103ea448c7034065a94e05f403281511c8a384c2ba955082a304940be803f227e0174403880b209a22dc26b92bf1a862b446a390a280cb05f47f38e45068a05f456e93ed0b5200fc05a8807209a203c42b8e1f047e08040cb914902a2084c1c384f1268e002c03380651c820a1484f851915992b769f685a9007e02d4403904d101e215c82286f11c3e08fc26881d127b6065c8a4815104260e1c278933f268e002c03380651c820a1484f851905924c2456e84590c453f9e0be803f250a44fc02e880b27da1ffc9f4880b116e135c3a683e90b52201c0bb823f024a1314100815109e23f9c14087e10b32056c20444f1900e41342ba93db018e4cfc27854c1a73e3b82a53c17d1e2d51e60e8943ea8ab15ec918543f8a5617149cbd1df28f14be63289174a58b15a40f34dab8b5236aa8e7c51d09e947063db83aea1171f0c2b486eca0c71bf425c902f8f721f7a80fc7e70ca2437a786d4330c424d1a6a4c6511a91399e03b877c9bb30e1497c4dab8a5e51520bec17d1a9b1f9c32882f71a931c1c86f4cf3901e1fac318933a9853175c8224ac9a0aa18c61938630946b0dfc1c182a492c31db43594403897240ba0bec7e70ca2100c17688db02f92506384890d8a2a258246dc52b20c52176a7d885a8807100c8e74761a28a309c9628d50880705f41ffc03f072b02d440587ff0a564fb42d487e70ca2407a19ac37f2ac50ba628a8592837302d48d488df100e41342ba928523ee090ca17417d82fa0ba4723419d87fa09c49e4417d85d2217420188db068a00fc05a817d05da06740dc91c92041067601f80b5101e1fac3f38651064e06747ad933b00aa09b41ab82a8833b0c9c05a880f0fd64dac93c417d85da05f40ce900f042600fc05a880d1096202c41287ff27da16a41a28a35072a36ec6db8f5b0372422c810419d85da0c1c318417d842600fc05a880b116e1ffc40787eb0fce19444858345064e0cd4486900f146a1af46d5933b0602002c13983ff011605f44a08761185246fc0ce927919e528d60f180b5100e412c40787eb06663e42486c327016a203c3f5920b2676002c8e048db92160ba47f441b9807e06e2318c70710e9101e38386ac88070ba42778fc485d3556c17484ef1c290ec683a925a85d300fc05a91a911be4e7c174439583be05fc1d88631049d06761ca819d1b690ba6174803f016a0d1456484ef1f810de638386b485d300fc05a91a911be4e7c42e890b09de3e7c17693970ca20ba41b5943e866710049e4800d036d0ba6277803f272e194403d82ed10e6100ca6091c906f23ecc35e80b5101e22843f580c5068a0a9c1c382e91e5a079428c8bb316fa546c366833308690ba66a5805505d20aa48df826d294e3d921bccd4b04260bb4439830706f2482c8df8f2d129e3d92201c03f016a202c3ff880f0fd64e5c32986570ca24fb448584ef068a0c9c19a83371a92353435e933b0602002c13983fd011a50741f482d710b6101c7d9840321c61fd47b285ab184e3cb2203cd4d1a9635241a2830706f2482c1eb8f2d02b216ac4a084070fe921d625c837290bb236c72388db10ea017489f8807209a243495f913f09de0d1442e8fbc921b236ca674875807e28d417687e7016a194440388bf10ea3c34383890d0d59236e46d8dd909de15d488586391c29376627788db007e555c6ec48db807e1314a6a857500ba4e5c89f90452216201c40886cb209a399c46d54d5807e02d48d488df09de4e7c77154cf8e0e00fc43a805d227e1f9c40586510ffe0234164943e90eb1c1c51a82ed0fce1944a1f44ef81ce13ba199c46f05660f8c19988750949532e2fb81cea8fb1e64230544d8bf6077429d542387d65132a0ac65b21053bb677686d4a803348c69283d6a78b15ec3fc530f860e0dca984c1a10d6a44f43ae83faa6031a1c35852fb83ca517a952c38b1eb51f063ae930c8f5f1ebc3e091bd0e7616dc2ed91df0b4e007c27a52978b521e6452e523180ba48c275fcecf03b23afa311c19704021714311485d807e15e442e5285a27e46ac95e41958c0a047c0ca520b860e4e020cac20100aa02bc302920b0236065292cc6512549449e3b587dca08b15d43fb4eed807e411251ac90b1dd91f1651a83d68c630794098841d0116002c97244ef81f213bc31880ff1c8d18c689384ef0e0e130492c92850aea13f401f80b5101e201c405911711a222dc3ee87df0f8a1e64710865b26921b5436985a90b0e14e42f585d30c614a1692c84fd224e13bc38384c10d9200fc2688ddb0cb61f7c3cc911d0592453a92cd12709de473e4858e20a24f03e489384ef01fe473c7235027a04e02d28e7c70709822f6427e84ff05da1c1c01f80b5101622dc3ee87df0d6a1dac3c286510cd6136c2d48c691c86543c2f55155816a203c40387eb209a45528ddc5a922ef4f142c5512781f2449a8aad36b0191449e27791270e0e0bb401f80b5100e22fc3f386510d6a1ab428c86890c2e390a893c4ef01f237a288ed13d0eaa1ad2277c4c101fe00fc05a880f222e13bc27e8505223a017427e803f016a202c3ff880f222e1c1c2608bd90d92134489387dd0fbe1e1489e82c9011205dc2fa860b1ae2) (ReplayFast.packedGroup 6 0x1762853c505221530560718c6891c72cb407183bb07920e041c28c270c0a2f540d281cf03a207e40fd821311c613f464a8cff03a218e401d80b3101a212c128825302fe12546258c150c1617d2471c6390ae6429c8838c2d02fe094442588e3273d441e01d9446a14f30d4637910723f934be1c183850996486260ec1f917a9306e2658383070a012490c409f8b8a027a60cc20b2471303e038953496730f6c20e90a711f52cae59c8425165530360fd8bd4813f01240cd8dd8812f025c04f912e979b1d2ca8b4b3386322a12596cb2d1a5e18e4599820f17aa34345e681d319c6171491c4bd58c0a088a5e6cd2f078a0f246868237042e2bca5dfc20f0f860c6413d4b339a5e18e45968585078a0f2463d8b330ad250bc686823703aa085c2fd8af3226e08346714b2d9a5e18e45964b33820e042c09d90e71ae52cb66b783c50776130c2c2838106fe566c5968c0f1832296c2118b3318362f52596c38106fe2efc6068a4908522cb460d8bcc977f0dfc20e841f177e2c9c5198c1b817e0c940838c25021530561c0837f183a567460d841d182956761c0837f084210ac6064c1d87020dfc6078c19084a3072acdcd6f078a0eec261838106fe566c6078c19084a1edc60e559b87020dfcacd8c0d08561edc60d559b86fe107421087b71829566618782ed0cee0ebc22d82a6ab2f19cc38e55958cee1ad2181c4270605564e282817cab23211c12841f38236103c0f9558f80b248caac6c75d0e75562e17291b0a37f0cdc83a83bd24b504de09b813509a610ac3694e458bb639121cbc3970cf60a9a19bd1bf07ae0cdc06b55898fba1f2439d55878de20ec2ac2c5a90ca21c62a02c6732809560e27f817cab03152430a5575855209e4aba557f85da28d2a53c5c5294e1804a294939803207348408489127155f63628418aaf724f43b8557980c624a49be93aaaaef4c5471d45fd8bfa484aabac2770d2a101a981c0630a064c0aab9c4fd20a539160908e44a2770fcc89d51ab8066022c8d58876aae31c04ab0556f85da55ae383956aaadb19f4a3d556b8cfa149435a51c186164702ab4c70708054c0e98193aaa77b018c27f88df11ba238445a88bf0ffe135ca9193bd0119558e32895618f6e15a438d93a50dc94c0e3ff9302aabf194438d4b1b89fe2c6aaaec5250d5d23e610b93070bf623e2aacc7070fbd555e328947aa4970c3c33a924aaaa314049bc5545a23a1f52a9fc3eb05ad54de3ac83a4a1174a84845520182364802592c38b08022c92420c841260d253e1098227129e3e1aa9ac4c9009a44ba47ec03d017111863e184609083340c42088fcaa3b27dc1418a04aa3301040f094faaa1f2efc5bf828317d153ee1c58134a9b70e2c1454cfb807a00ec797485383ca0e2c42980b899ef33ec67b83d698e731cc63883d6a9ab012c51a48f9907223e431a4dc18a5e1aca6dfcdbf1b820f5aa67c5ef0c021782a60c76f0bdd4b4610692d0a94f1714447545d82ce08daa17c7c320d54ebe3dd906aa6031db4390872d26014a1614190cea1431cac85050a3a79a02d27bec961236137be2df811d029d218e4318dff03b237ba0ddc1ff0f86121a0dbc1b7037600347a3c539060508b61168f7d03c63d8a0cac20103293c4ea2e8f2b03c63d1a722c5b70b4d1036114840d19d538ce2ae860526b9352603b85172a3133e626b84d50ca216a436b4cf5807e2df605a880b116e135c3288c28965f2df41418bbc964315c49d74b1586ca236a032d3ed007e02d440588b709ae19442d480650dfa1c62042c2850012021409a4b038ca20ffe37e830480cb2c0c07e80651606529c17b817d162a2c841ff8fc303be352495d45d78ca2175a590c17d007e3cacaab8f58962b03e4581c06502fa2c0c58a8b211bee384c88f88072352413446f939f1c8a1c2448692cd1c812c860328b03162a05f401f84c5068a0174942913f27da201c405904d0ffe22dc04684d707d21d3467c805d257e3caa58ac17d1d82379c770927900c6447c78791a911be4e7c4a08f12960703fc03294a702fa00fc2628345016a4fb4403880b0ffe22dc26b874d160639147ac928500ba4fa41f48cf8960700fc05a880b116e135c32893ed0b5208fc0be83450cc233d46fb8e410a3238cc58181ef1266381a581cb1506d20d5c1b28b2f164242945814e3383a2079430887bb1c6533d601f80b527da202c45b84d70e9a1ffc40384c5250a01749f483e919ea33e68ec90ac99eb33d467c90a2a72722d4984c12f09a90ba62be82e8a11b157c7f3c57d21a13c0629585f486870dcc1de83429d9f065c9c94db589821f7a032c065007e49646d5c6fd18534fb42d48718963715c458d4add842e3b3a568ccc5198e1cea477c5530c2901960328dab27d9198601f8641816a13c68d488df100e22fc8268f0d285d0ffe01f80b5101622dc26b865105ee30a21cac2f71ccd054682688bf1e190196032839507fe05441ff82ed02fa00fc72280b5101646a49f688b711be135c328920b1c6616a4ab08055007e065c90292e71b6a381c3cc838729c90ffe0be8345007e4a149f684c5227e201c02e827d10161ffc9f488b709ae0fa43a6908d0fc2166440787eb024a16cc1f4908d11de2364430866105ae190415982fe872b05f401f8de7072a05f403282ed007e3c4c05a880b235222dc46f84d70ca2)) (q (ReplayFast.packedGroup 6 0x8e44c1802f00f6034457d8b011b1a0d2ca4b42399a6a074c11c8ce895f30e041bf840103722bfc563c4291715273e1a283c507760e046948d591a1204ec18c84c3220e355a0e3c381070a071c11180cf0a9e44ba0d8c09f068a16140848c9d01560e0c1c28ac715f200bc0678d6b262a327404f80ab07060e1457c802f00b601ec634941904f60eec1e3834505f60b4404687fb169e02ac1c1838515f200bc1dd83c7013e0d1464e82fb07022de44e7805b078a0f2413887e103623644a004af987760f1c04f8345193a0bec98a837f099609ec57c8c3f188a313c02289d113ee0a0c3374af993a20b445dd8d29068a0f141dd84c31aae12744fd4ac7813e0d142c2810919ee0f141dd838106fe013c05d811509862be45638b111a692be61a28af8a3271ee42334af9878a0eec1c0837f09862b4e5888c4a958f027c64e8345078a0eec1c0837f158e0b445df84c31622355a563c09f262a32748a8850507920eec0d283c7068a0bec5698cdf02fe2b1c60e81d31a112b4e1bf8ad304e2432457c86510492543a8a8c3c9077606941e3834505f634dc6ac8c4f19da0b440bf8ac7183a074c68a4cf787760f1c04f8345193a0bec98a80ab0b0a0e0c1e48385027634dc6cd8d59189e1bcc168803713a2525c6ca807b005e013c0d28ced02fe2b4a64ed3150156027c1a2858507060dfc02893cb19ee44bc08480cf22a20ab433b9529193945461a283c50776130c1c08385062e02fc09d81c71a6e362468a9107893a54b282ec32b19a933de04f93cb262a16140118cf7062e153c1a283c50776130c05f8109044604ec69b8d151b12075c24e898e99ef4c54055805107060e1401784cb04f6027c1a2858506fe0ab415286a5021219dc3538a7302761bcc6cd4c9d813e0d142c2807b027609ec69b8d951b36313c67686f32af131c605f8aea98c307dca174c05a08e472a5e0c5032af12cb637994969657140c9d5497f86562ec2471cc6905a235aa0dcc38106fe2dec05f907c826f0e041bf8bb117fe30145fd80bf0dc6108c595411380a60c5c8c9409f965a044c6a5809f026d06be055897e826f335409b9467035d04de0d7813700d2238c5e080330a0606e25e0cbc11875238e09b8069035e15d496088e2983313fc0324bc1a85e074496c80b6826f06bc09b8aed1876017496c913e95db0f141e4823b16b104de0d78137100e238e47192c3285d238e6e48d0911c60c1c8a08d10826f04dc0d792d716b2439c68a84d100ca2bb427e82f706f12d661c08385197504de82681af016215d42c28381070a345c057942f184e18140e881fb19de073c01d911f0426203c405880d018e445c412884b00b60024a9a8d9500ca13f46ca8d8d1b521af409b817725ba35741918bc0826f04dc1274aed8e6e1ca41e383c507760f24343804b1a5e02bca004ae984e226c602094da835f26c40d78c1d220e336c57487fb15da03bc61d4aed983a01740bf93ab283a13f48298d1495d330742ba904d043602ac9a391f71a2e25fc61d49b1835e0f141e48381070a49bc638497f808e34ba0d7c3c50792069c11983c7077632540d7910719ee25fc0778c6092ff4c6c8a884fd0a0a16a498c8d9a88c30c24028957e835f08540d7820f27960c34077952908222ba40e98c3519da337c282906e835f03bc35e82150aea11842008c4b00ba47dc40a88170ffe06bc4bf820b19d205fc98d941d09fa414c6c4497f9896017410a897f1c4506be20081d3035e33a49098c19098a173c6c444618d7a08541c089b108c2312c02e8e2288c3075c57680bf16b1027e6a58113165a0f141e4838106fe417493881a7046632746368215243211840d3838118fe10040eb8aed013e084290cc58502053276a338c9d001e30c264ec1d5243232c401e80b3101a20f404f93071939519e0ea9467016d118618784b908c1511e10d8c6ca85f0f141e48381070a4f5611d81c6a5af0f141e4823aa4e3044c1e283c907020e14691926f8c0a08ec0e752198616238a8ebc505009231a28c9c38306fe1a0c156505d8226352c596831101de41748eb921907760f241c09193024a05fc0d2926f26362efc65e840115b149be60e8d22a327464ca948c1d19b5464e1e283c9034e08cca948381193a08545df919319d14866618838106fe2efca948c4b186a07849379219188949bea948c3500862efc62581e107060dfc02892b5055a07e43288c3b09ae0854088840127aa22ca5dec38b1779475e82e80ef06220e041bf84fd0a0a1bf45df952923ae312c61a8c4503c248661c58b0f177207e42008c3aa32710045ac505d81de464c27e921920ba313a90cd19309fa417427e80ef06220eec1e4837f0dfa2efca9491d71b1233b40d28d59071605fc56b519381de0c4484b8cbf189e15d402e821b23ee205c3ff9529275633b289bd2d711b9425e07783c70792014c05584c9212e44ba5e0c6c90e6e1ca41bf827d0716196c3438bc0a20f013c1058238a12f020460ac053246525761c1837f2325238e17594d48f07548c93888c08227044c6a5463582ee0744937427b84f6313c2818d9484f7141484b41158f8609ea089cb2d11c603746918c15192a003e2fd82170c7215cc019895703aa003c08a811323fa201c40691a920962344219884b11be0ddc68186350f06094c9cf846d0f8e140c47ac95d11ea) (q (ReplayFast.packedGroup 6 0x31a42828039292e21e4a8d8c8890f3526404e8cb720ba21e20ddc09f0376027c1dd8622977b027c5b6c37f070a013caa3487b87060dfc02a82aa90f30d4443c887b10fa21a43ff88e5011a162c00590509433025c04f8a1901b62ef46348cd516da361250cca19175a2ef62828c68975b52b464a4b6d8aea0174a074a198072010c61a496784060c648c940cb8b5a241204ec0ad07060e1426594bc812f02f404b80310096259c50c809d01950d062b4865124d5032e05a8bd519aa15d45de84fd101622dc403904d101e21f404f83c7078a0dfc1a08d8506560d440658353042612545ff85a9033e136c1358b59040e2db418d828317590276018896719aa28645de84fd016a202c45b809f013a136c2d48bfa813b194404e4bff813e2fee0cf85f4813b1bc404e90de977b15d405a880b116e1fdc26b86510de230a250ccbd51929259e070809e869f17842f941b98a92223a04bc09f012e038466a419389fe2ee204bc097013e064c1c2837f0402053204bc0bd17aa025c64a81b9078e03141e28339083615d45ea809f007e02d4407880710fa413450c84fd1b0a0cac06480cb00b6067c04180a905920d3c120896712d244ba5b6d2ab1a1128661e380c5078a0ce46c2832b1ad62db428e8a191a5d06e61bf81b8812f02f404b838306fe19dc99b4b6d813e2db46448bb9a7da2ece2d48baf833e483a5b6c045013e415440a8817116a230c26a94330b52174c4f9c19f0a5e17b204bc0c517aa0f1c1e2837f06360ce44f980af1a5e2db427f8baf1aa635bc6719413177a27dc04b4baf89fe2eca5b6c3c7018a0f1419c831b06fe35dc6ae8d8d17f633ba4f9c3c7018a0f1419c8bd506362ee45ff8bb309fe0cac1c0837f175a2ebc4f98b6d1a5e36325dcc31b07020dfc6b78d0d282610045dc4bb3865627d44f9809717652ffe6ab8cdf1a1231dc195804321c52fee195838b17592f56076809e97a7038c09d497f87020dfc186897e977f07bc5ea4af98aca2be25b6c38b0802336a5a7c5710a0602d4588c807101622fc3ff84eb011614942e981770be52be633a926092ff12dc22f4223a86618842c44085801602120d6d2e10179045633a955c817b0f1c1e283bb079236fa04fc585013e0d1405e8115035a04ec1118d9b15d6042a111c09f068a04542c281ad02760e0c1bf86f315f22c445758d590096088c407911705e63e82111c1ad16222be404f8345022a161409d8aeb1ab230942a78d3712fe02dc9eb81d104463452588c0bd013e0d142c2810a95f302f404f83450b0a042c04f897f1b9246a446f86f3068a04542c281ad02762baca488d3695d702b460741ad8b0a027c1a280bd020d0456575897f035a352c05b8dc903a207546068115062a3422575caeb2a62352a575c1ad0f721bc439983c515a31f2c3ea40a181420264017497f817a3252418c03f257602d40e893da85df00e49de423985de0d3a0dcc3150cee46ba0d6c09f068a0f141dd84c324a906ae37c87de826f13fc29a40bd817a06bc98a809f026e03640d68d291a6e34ec655857112a2413411c88dd1a8a1bcc0d541ad835a2efc0d6809f068a0f1c1e29315017a04dc06c8339035e1cdc399872907761ce426181b910620cac6588ad1197a0c5c27f849d15f120c60d780ab047235746ab84ff093a285c04b8c028473011c1c1837f062e19dc15641b9868a0f1c1e283391ab2362465f8317093a25fa0d6c09f068a4c5405e813701b206bc02383c5077606e40d684c3106215c411c8d9b1b1232fc37989cf893a0cac10d94cc90630d141e383c506720e046628d8d0656332460e8d1684730e0c1bf8571139e333c65e86f30356237c47290ff10fa416ca0886512a7506e66ac8d5d1ace32c427f8069037106b6023838306fe0c4c87c4137817a036404f9315017a08e409b8045035e06b469d8cab09fe254440a8817116a230c26a94330b52174c29785ea835b027c1a283c7078a0ce498a80bd047204dc0228271035e02ac1dd8bbf09862c4419581ad017e2ec44fa849d012e363427f8bb2835b0d141e283bb09860f241c0837f285e08cc0d6849d17fe2fec2118b1e835b0e046c68d11042a20c45b681ad15d52c4604f8345078a0eec11c9315017a04dc5df84c3035e1cdc39987290e722b4465e84ff093a2be405f8381285e54b46514af981562f4c4fd8096826f06bc1a283c7078a0f2469b8d9501b232fc19c832b0436415440d887d026e318418c823316a904de69b8345078a0eec1bf84c31b1212741a78bfb050604da11cc0bd035e4c5404f82391a6e366c6ca86bd0ae22be406c8cbe95f309c4195821b00d2033211cc09f068a161409d82391a8a36a466789cf89fe254482688dd273d08e637985351a0e13fc1958cc4838f0cac68341b98de60cac7f641b18a0a14d2068c6e30d0d02f698a80ab013e0d142c283c507760e0408481b1017a02fc0e380d1187630fc627813b0632130c8838c4a81a3161404f9315193a0d1408481b1017e02ac05e81c7139e0eec1e382fb078a0b4411c8319098603446888d05093a06e211cc09f0b0a4c5464e8345021206c405f80ab017a071c4e782d128320dfc1c2813b1b3645443799239029a525c2f28d950bd22cc2068c09f0b0a4c5464e8345021206c405f80ab017a071c4e782d128320eec1e382fb078a0e0c1c284c315f2) (ReplayFast.packedGroup 6 0x66c1d051ff8ed61f528c9c483214142ee3b5848506690b0e240876d05860cd2850d3d5046541fe1328143034939be3908197074132ee65d8210968339bc0eb8e7c95ef0e843938122838b0b040e2416d87e611fc0b6937d2121071616282bc82db11fc85d83f316822bdc20990a1038a008c0b64b45aa7e1cfc5a241c5a1760fcc23f841316822bdc39183a11162071483f89e3057a14fc30a50b78e86508a5a2d0b70ee12d069be911495ef4e0c23f8af723fe41e257bc5490a9e464a579c47f08252bc65788af3168218b45a54af38c4e18845a24af195e62bc430f8af6a7070fcc23f83a126fb1c8c20953759ff21bcc80d53658bce13dc2f0416d88fe41fc12f823b02da130c03c80e3005e01540d2507f84ee41fa99bcc2329910af60a393a285730af415c43f987f251a405194ae8f031e0487993b4a64f08548919590a63f13fc89b52d9a5b2447a8c9c54123254c163db8486a5ff152486852f98ac2434296bc21b28a94b0601f91e3257d4a8e2e7943099c7018c0bf863919c54a1e01c92a3227d49c62ba902927b949be008933a844715d445988b7209a22fc4708223268d49ae14b84a685730ae401752618c9200ba92ac6f921bd491632d8ca2a4871be48fe523987160a1a90cc7b70c21483e2a193aca40b1d149f8931f127947f68fe92a10f6219cc37351fd8dd21bac3398667250d0a3601b8088850f0a340028286a3af20e44348332a3731004a24827123724f227b1d01108023d8a8eac045282946be391872f0d0d465e37b8927122624fc346870f0ee52abe1048aaea32741e4209811b0c1236fa8b8c3cb077a0bea8aad1a9220e45528b2d34727062c828aac8df164145460ea9123100e2cd2855c21703aa42ac59a51498b8a42e289bc06921c5412694d904923e944a60318ce2a20f054440350b18222255a557c56d06322aba3d1c28328e91e8639787310bc20f4434a44a787e253fa246c2bb0919128e3d0870d0f450ea625383a909452f9e3a28b85a1624fc25b5c46f08da2e125afcbe716be187c5b54be78c42189c5f350f9963a0692871d137273d436e0bf92bca15b131c031850322c9417e95a82050211414695f938329213e8601b82d120bd1446026851100ee02a26a5c2171a9539162b49304979b10945e64db9807636e2686c5c52291086612d948482c708640b14837806a20da673c0df1a1925fe101897e92bb046c673439780b225721c8c75107210bc617883968c0f181c7224cfb807e33ea243c201090d0ebe18583ae9e6f0faca844f0d82ce4eda69fc09f1a7d36ce04b8db29c1b15e48ea427f808209fa6dfc0af25fd36ae0f094a487374e241cd4da98aca4dd26c8d1a91b91363616894b89adf0b440198dc92086202c00594d696232c448fe4d6780ae065c2e492049abb20544608f0c9aaf15d402e93852881354e29784ff033e4fbc2fa85d30b52490ca194d4ba60e18e40e9817f22e1242603b89089a8b00ec601466189fe198269dc03f09fe553a69ac17722b934be29491469a5300dc168808c9a2f199cacb4af980a62be2686c0dd027534262c5937d2579341e29286b29a0b1304aac4cf78aea1bcc814858a99d3564c09d4b2d85a22cb2671c5710a064e6a66fc54b0dc9336e24a9128999f465c40c4cc98a3e414a65ec57f28dd14562be85151f6132de86d943299633dbc10e8ef2995752dc154448d891a5202651c03f248a136a64ec56918c318140f7930484730cac11c89489897084c9b24c45899602ac0fc86051c8a15649e093270c9613da614c60503ea183a0f9c60903e5303e0ef90ab223d303601a90ac98070cac8aa4bff827604125fdc31917752ef610a9346910b0e3444282da87230f7c0988390975b1d9c31f8f36971f07740f28eb296271b0c3274ad38b4a05bc0914aab80a2383250cc05d1625259e04f8d988307060ca9148f7a35202d4003939090f7335404b809f09de368404f837f070a507c5df8cff1266348a408c1770c4b14942fa445f80f6160427b41ad8402065c31240bd85a2204204bc1ad1b4202f404b845f10f636ac0e1487b813e141407c8c6888bf02f404b809f08be081c0e186510cee027c0e892bb0a0a259c01f80b3101622dc26d85a901f231141388853186a065c8eb8dd888bf194405e8097038600fc04f845f10f60c2c05a88f71016141445b896709b616a407c809f06fe3114138885328b230d243dc09f012e130443d496781f2312a47bc0970fce070a43dc09f017a025c22f81c307020dfc07c80e700ca1414569445f87020dfc25b830f08bd070e04f80f3192906ee1bf80bb86160bb433b82a6812f02f404b81bb038621ec33b8c9507060dfc05d487b812e31a405e809703761bc40e185050cee30a205dc317256a02ec15643b38a320eca408c05d1555070e6348811013e065c0e18c95013e065c282837f11ee4fb2408cc69007214141dd83c705f61bc404f838106fe21ec28c8d850d6a194426b88e319fe35ac45e8b8f10220e2c05a8d9312ce325243dcc6907760f1c17d8d850e6e0f1c34a80390a0a1bc46b58dad20c24be435648798f8629720e1c37f070a013c0e141bb812e02f404f837f143206ec328887910f631140228bbd185a02d40cb880b116e136c47bc5a911ed21ee2828039177a2eb243cc67703770e0c1bf81bb00aa21ec15682c9062e)))) (q (q (ReplayFast.packedGroup 6 0xcd44b08123013604840728bd3039640647dc8639162d072e9ba8b188243048439d86090395048e041875d06fe2bd409180e50475048e2d086110b6e048c39d81a70eee2c1c9ba8bb717022f3c5f9847510ba0b6a583cf4f1d4a077c7dc43358d2e1c1419a85a11b450b0e16186b30e0a041c06986110b6e33840914b0580f2112c14941cb8476072a57bc03f1a152bd657a81230b6e184257ac121039618244b0875d06fe4d3419a440b8a7e184a1cdc2a3052a1d741bf8c2308160e6c5694af181320fcc0cd909c866b0dfc19a91d1058d2b4e3cb915a94971bf434349a3899214fc375868691df23bc8be499b9e6e0fac86349938e861dc24c8c5750a0a48c24c1c4830475179e3bf83eb29e116860858bd3020d155e280817c8a8715d4684447782763fda205c55729410e6e2aa854f005d0b86302860102450a4e0238bba813301e4226844f07e618440a48099038b12ec0d2409980f21134227861102d2112c025809905c2129a04cc079097601e4226844f0c2205a40258149089616dc2f481c50aaa153c30286030246026414941c580f211342278611029217a42db90bb02d2112c21b86130a861e5c0e281cd28d22f720e2c04b00f2112c09181c505274e0c1cd41c58a7e151404cc04b01324aa20d4c0471509026e56981230b4217aa03cc3f300f2026c1e584c30352065c41a41a987e601e404d83cb098609949c4415788ee102a0a3c4272a2d05064ce81a9005d03064c88993005d026e03c8157106a030404d8141038a051c24183cf2176278c1bf91310fa62bc40cd810b0bce4e5a0abc0c101364e240a0c26529f9026e0608141028e120c0ab90bb13c602ac2b589a304ca4bc488a814320fe1c9c39e875d2956020c13e860d28d2457c2a7809b13060a4c05285eb0bc24d94344899a85b70fac15982da9337292c57b87711286232c4cd8af50c4e2fc257bcb690c4e2fe257ac4e51336189c5f28af517bd266e2728b5b1336141a57ac4d30a0d292e5da8b7f17da2fa415983eb2852222204dc07701363cca4d1c56b038a051c2418157217601e44f1913b0c22183c30082690fa62bc42f0819b239204242b082e885cb0c74061416da01e38bc28190068183051c241807902da278c17285410396073c88a814320fe1d74a5580c1111e0c844d140c18182268e1798bdc85cb278c17292f11329266e5ae8b6309a62d924cac6050c190b960b681470906338215ec53d2b0107160e88147090605b40e282e514960af44ca899b1ce2078c7b2499b83ae077473f49959efe3ecc0ea8e9e930f2d04808498181461ac215ec1d113c60af4308435f8df21f5215ec0ab02da051c24181d105ca292c03c81c502ae278c1f994ff0fa64ad4a9493a30ad64d0c14982bd0c1e481c04985f706be0424486808086bf472406f8ce722c2402480e90171f763e1c2638cdc85cb074489d4291801621ba13bc63924e10716258814787e601e40a3415780f20fcc2408147898639bc19a40798522362c0a0853f0a8a0fcc03c933702ae09dca558147038a0ae4203427782ae0a446c5814100f214fc2a282770982260a0abc2e50bce05b49cd8d8b02820d7c4c0815715e9260e1f982bd005e52ac02581a48e43193428c869486bf0a446c580790a7a0d7c12f80d686bf0a4429f854507e6362c0a08079266e0d7c1ac82c30d59097e12f80cf890608da03cc2e50bce05b49cd8d8b028201e44c0809b04d2278c1a2815713061c8413e83f3034a146404082b1132a2bc43e789870e86508c5848b070c422b9a03cc15727360b942f38079019e2bd2390c98307e60dfca6490910e4241d4162840693074e6c4f182ed267e18420a0c3f302822bda4c0c25f23250a463838291267e1f541f99091095e1c8c3e5429184fa4e6c0ab834513c6268c14882ed13050a464c0899b032e05b40a0939b232602b458283f306fe0af499b829104ee41d4383918493032c144cd82e50bce268c13e939b02ae0d144f182ed13060d744c082bd04ee2bd2582c157273605b44cd819b032e0b942f381411ebe2c140679192960b14ac081807915eb42ec57849839306265c57a87430586508c15a899e95eb26244c190b7132d268e4cd939b02ae0b942f38b491686265485d861f169926560ab816d27360b944d289a30bce2d0c5a48197028209dc15e80792326188457a4987967a2c145a28b3e930326544d18981216e261a9cdc2e5014a41fe1f9907e9ebf2aac1b494ab028e030a6c5c16d184e266e17283f30982266a0abc70702ad34e60f181dd1ebd129e13b82a882af0fcc253815729921d741d0939b0cfa19dc17284fd02da309c8d884c1193208b40be8d8b03c634e29d1c53f0a9e183a9cdc37f07e6129c0ab94c90cd61d748de83a102820b940e889e30bce18442d394b0968308b45a0539185de4e7a253c1d113c60bb4253861082af46141f9836903a2278c1bf86110eb253fc0ab827720e94e264f18610933714bc0d242e585ca278c2a2899b0aaa183a9c2c2b3284542de15990b6a7071db4358537d8d2a1ac2172c70705c923be2a188ee9ec33d8480751b186d254a2172d1b10eba1c841bf86b5095e0b928d8c3f30742065c1f9909105da278c88a937d272e0e841b495290206278c88a896107e60e840a0909106fe1ad4359866b237a183c29f9337038a01ec8d8537d87e6) (q (ReplayFast.packedGroup 6 0x76c5928d58870b194457b42c38a020192150c50128ed02061508081012e36da150cd8501d60a846c282c30afa0e1407b8c94870b21ec03242c383fe2492150c1c318d102061cb8d8501ee0e5c161886b1b0a0a840be8c75038630b4040837f19120e14636944708f24d64328944e870b0e5c0758d84854321ac1cb81c31b0a0a842a6887b18a603ac61f803f078a0f241c0838518624b2c0348c3b27aa0744971487b8a0236b22a6cc2d0a023222150c2c3072d020643d84fd1b0a06cc39b87290d92153434382a1072e070c075855d03fe24942a3808091330da43ef487b9b0a06cc39b87290d92153434382a10ca20e5c0e1817d185a00e435e84d7210622f43cc880501d631b443d8c7521b64af463781770b8a376243dc1ff1b6921ae1cb85af81fe36122a6c397162a361223ccc2d18ee31d46448c6d0cb6511c9ac446188c236121cbcdb71b0a027c2778c951b0a03cc04f438384e2196c35e886d23aa41b445d84250b5d070e0e180f91b09070e04f8db701fa36120d9d0e70366361407f81b303860eec1e490f8838706cc29081ff0e720f2449285c128ca17b20d9cd85036636dc073809e836736140e18bbf03650a668278a18836736140d9887b0386332c68d8c5903660dfc1c2941f209233c20e1c1b30162040a040c1ff078e0f24174859301020a620d9c1c30366323428f81c3036632341e383c507760f240758c6d224231bc07e80ff185a31d411d92e9288e2d6440a8c73107217ec6b441b381ba425a090c11104e2485409087e5102a21ac06381b327910b0e0ff890c852b01a4960425b8d2e1a8c22f4225a06244fa0ffc7070e0a36dc0ff82c90de20f1c1dd809f012e1a7c35286a904b60bec11282c308be0a541c191fb18690a56364813b19da2db414a43838de2451c8fd8cef20e231ba161cc69058636848a38104858700e41cb42998a9a44ba112c6f103fe1a7c35286a904b608941e383bb05f6025c36482c907920b0c0288bcb08f209ec14c80810276368214cc051015609f41c1838106fe0e1414c8a2d148a29d405f90cf0846030223cc45f18d2368401a83978a0a526466a42c38586117c1cb8c2d18da320c01a850529310e5e01d887710161ffc6d08c6919aa14149f442c3852a11e469d8dac844b0f1c0ff83bb0de2025c364869f0d4a1aa412d82fb04fa027c11f82c906fe13448a380591796041422f82c306421af420d8479007644d43cc822503a2098c1cb4479985a322401a9496872f00ec43b9119226a203c3a3887d06a20d542378ae50942492445488ed1106198c1c6863f182d0b0e1618c7a84b70b24179809f1ad6096c01e80ed1929096e6c2809704b63684575952f19aa0cd464a425ba2d2025a0ffcd8504b636dc04b86c903fe0e5c09d8aeb1b410e5e04b8cd50aea2f546a28c9483ff36dc6c281ff0de211e41cb8c688a6f152c27b439785a235ac66a839700ba3684282905d1fd911e66db8d8503fe238c04b86c902760e5c6d044638df204ea12dcdb7013e0dfc0d68cfe844b0e041bf84bb08c507fe0ff8d7d013e08948598ff0844b07fc20d853704b635f404b86c9013e081419041ff8de236dc04f80970d9211e40ff841b044a09f412d82050649096e1c0837f16f22ddc20e842504b62dea112c1d1012e1b2404f8d6b072e368409d8225040a3252112d05d044907fe04b889b03fe1b246b583971b4204ec82e41ff813e364c25d81ff0406226404b86c907020dfc13e8c9519fe0c7c01d947d2269226e6c9889b013e08fc1e383c509760cec1c0837f170e2dd45b58b8307b611742508b8911521d2c441838c9137025c364809f078e0f1413e889b04060cec18f8b74913741cc04f820518fd226635e809688f3025c29b86bd08f114de1c0837f158e41f412d8537084a109c57e453787020dfc5c5842f15fd11e61c0837f0a6e11e45ca8b8b0fa21f4c5cd8b9717321de43a294ef27e111e629b8097013e27ac44c889b0de21e643e987cd0da2276423c8ba0913714dc04f89eb012e1b241c0837f11360f849f8893d110225fc5bd8b9f08c62bc244dc97f1739226644c889b127e25549f88b9d0fa62f345d349eb86fe2e344bfc4bb1b2514de04f823f07020dfc29b8b8b08da2e441f388a59382128229bc495013e08fc04b86f107b625fc23684a11152229449f889527e22bd43cc87cd0da227ac5d48479923614dc23c4af587020dfc2318d9295e31d2c1c6827d063925fe24a8381013e08fc4bf83db0f9a2e6c5cb9335265d2b1e1c0837f15e2107c5634af187020dfc57e841d15fd25fe39983c50f961f6242ed3f1127a23545e6425b88360f141dd838106fe1f443e984c317562e645c98ba308462c3412d862716a5182682d910112911516434922088f7219c8e5444f92ce25fc6c443f38aea52d219ac57518050b6eaab905a858735dc0e58c46854700cc3fb4295989e320c6cc8d950397140c019954e838b0cac6028950836b203c57b91170b52437436a41498656332a091c47b02ba222a090c86904e2484c00981b52791026602e93fe8127157c8684079812601e4226844f07e618440a481c48127067c03c844d0132024c2a285552265026629f854f2265024e04983f300f22bc41cc809905460a5458284ad0972112c2268437089e106c0178295053a09f43ae837f0cee19f4335852f0586) (ReplayFast.packedGroup 6 0xb5a5d3c4ff22aa4f0a404c8091c190fee9ca83fa974709c416890ac9743263c521842714cd169e006800b209641342d34b9f80ee473a47ec1e511f92e762b185c12885073e01581c9088a073a5cdc5b70c19169e10a94de89eb005400c85db0b4e152427a4b999ff20cac7854b97899e49825bbc13116ed2e561cb8081036634da5b2c48106ba0eb2443c3ed16c90eb61349156871f48dc05a4187825a10a41c788871102425445383ad030d2e4e0ae84711115249622690b486b30d644924b91838210625c6c1c1091211225c5c45924d52e2614b949484cb09948ab436387ea0d8c2614b8788de127a5c2c3ef0896130a5c1c2b505b92e062e0861096ff502c05b4b6d87da2db25bbc3df2a0d221686b802116ee39e23a7c74f050622125bbc1d31cd12dd60ae948c96db42fc3b94b6b808a45da5b2c745025a2e125aed0f519352d6635e880f100e1fac93787f884bf059c12f4b4983ea38ca59fc55d26b90c1637c830494bb1be43d286e485ff0cac60186bd000a000417f90471291218e02691ac8f5f1dbc2f944b7a3f641dc8f391a0855f0c5484541d98c061e2430a41bd8b8a06f2074c575214500860e8812503be076401d8f65004203a415788631c0a12dc6fe8a5d1c0e0cd43d78dd70276380252ecc3d18762d4a3d7c0b5101e445c16dc6f305b512de3dd84b71c0e13bc70084f38b82297225bc4b7061e2cfa157c0e903b23e4415781df03b203e47b242af81d2077c0ec8f6503ca074415787af09e604ec5a490110f7612ec0cf852f0be643343ec84912a252d2601d86f3016a34ec40588b7033e14bc2fa85a926922d2403b915d1ed52d2619a8ecc9687196c9a492970da927669e68dc891e705cc2f048a3816a44149ee47af83b23dda157c1d103ca07640ef8f65055e13ce87381d91f0d0e162d48384855f3dfc3648097007614bc47984ff1f1a15a43e186130a922d0458940e98042077c0ec8f6501f63822010c1df03b23d9401082af01d23b4a157c02113b2077c0ec8f6503ca04940e88d1b1d7e347480782af0f8629742d485c11f0613cc7c493ed09fa2c4a279c50127d90abe0738d1d1a3604ec279402193b2077c0ec8f6503ca04940e88021201e0abc9448f72855f347468d80c5096e0abc3d78f8f0ad21f0c18780bd14ba228c39283a302d22d0a3d7cd1d1a3613bc279cb491f050abe68e8d1b060e0abc7c784ef1f06158c02c85c1017a19c4a1e42af8ad21f0c93e95330c2500860ec81e51efe07440ec855d0042349469180bd9872319c2db87a88043076401080bd23462d940ec80bd0cd6468c7c381d103b202f4010803b055e473434488091182185c7c642afa41e16a49f6402183a2077c0ec8f650aba14ac2be8b4105d207fc3d78725017a00ec2bd866b0d2200849f384f30c1e179435882af095609ac10991e323ed1ebe3d78c38817b07647b581df03b23d9401d8b59017a2da25accb5916ba2da607f8f7696cb3e1c2808f8c96bb0cac9568f8c96b3157407f8f7709fa15f42c986f105a20cac8394b4da37a4caa5a0c76f0eda13ca563c4bb205d27660ec803b03ca07445a08ac716b22d347bc850513b241147644b5983b207945a081d11a22344c5a9d27f0df24e1a563cb4d1ef22d4c563901096a7564c3798f6c958f4db45634b4d9a22344c5a4d14b0c02180c2e64b4183be07647b28b410b82505a5a2c6f3012d17368ee947a89bb158c300860323ba13742e68020968307645a28b40804315242a991bd0d2200843274b138ad21f0c93f8c390c261a442a48b130043008427b4b4183be07647b2803b03a22d047c388f38f8615a452e86130b52154c47986f10ae645da5a0cb4103b200ec2c28083016204142c2813b1ede55547c24b4183be07647b2812503a22d045a28f8702fa3e4a5a2c5051f0d2d0e887826a968312dc18787c3167f228c5e886fd061e4adc41486c529c2542a59ec133071d23be3e188ee8aab18042aa85491a2d082610492de964b0fbc1fa82aa8f5b154429f83190f5a1baa58ac53f0a8e43423dfc3e117cd1ec63d287b122b51eb63d687bf22b52c3601c9356961341a41434b07a2e246da47ac759074123ce01f87c324b21b92458c2b3069254fa38bc14329551c46159834705ad1c3645891430fb117662ec893b0ee61c3438888f50f8d176687988f30f8e1c5c2ec4b0588de492257ec55b09b92a161888a84824301040904af58b524d42578c1f50c0a45144ae823a95d701dc28e80a895cb140c93a4ac78ae614142c589eb8de233d24ecc58519d240424bfc05d0aea00e4282920882af1dfc0ab492587ea0aec17d490581a60cf2478c21d23ea17ec92048eda64247d2471d4bb23e9226e28f928e90f700e48ba93e890d70c5ca944749920a548a341c0e50275171e1d292fa8a5314a48e145b38ca2088c26b45af825a061c85e93f088c310bc09984608b2b1cfca78454d87ce092c8059426871b1d2c215838c88f30934250418987f209f4867417582ea500a0b0c1610b2a04c42ec90a903111126224935288c31d241c788870fe223c44aa85b30e2e1e7a227d2b50ad61a0c92f85c70c16534a1cbc1b301020dfc1cb81ad19d90e5e04081b3072e42cc6c44397810206cc1cb8c83177e34546dc88072096076420085fb22f50e5e04081b3177e34542d78d8507020dfc2278461040a))) (q (ReplayFast.packedGroup 6 0x8c015860b13c603042148a2c82af133c016801d099a008c01585f50eae1ebc39d878b148a107c30580c081a3048c3ee80d102461f7a068c0d10246295c53a91270a8e14fc2c984cf099a319c3d887a90eb228b485693f1128e22bc20e88fb2022403c29a90ce81a3048c52b8a7314ea133c26484cb06fe0e043948081145a29141a5841d143627f481a90cf04fa0344355412382ae1f3c0ab87d32166055c29f802d003a008c2a3802b0b2629d4229812306fe0eec1e28a2d075a130c1f0896f047e098413389b7018205742d7412382ae29e45398a7502460acc50d834913ba27f460b8b8b14e228b415b93f11276243c87984818d1a1c549da42b382ae42cc2a3853f0b2629b4229848107ea0aca229c53f003a115422987b909761d9606185a08903055c53685470a7e164c85984cf003a133401187648247055c53c8a6d0a8e14fc2c990b3099e00742668023024612043b2c9610f621ea409d8b65056602a425f810889030fd426784cd0566361c3d442b38902130c1308627136d048e0ab8a790a8e14fc2c987652166133c26484cd1436361c6c187b10f5204ec77d81230592305c35586510eaa21ec34382f31c59048e53a8a730992132c4ee8f7d223a0acc1f583bf079609f426183ad116209844b7885b024626da0abd0b3133629dc84d8a750e7e121444383ad12de25c449d889502ae428c26141578a9e00b400e80230056098413389b7018207240ab903b1489428e26684cb07821782443d09b14ea121425d90a312de221c4fe50a3933614fc2a785e50c19266e53b909b14ea1f4453985470a7e164c242876b099e132c8518a71206a286c2f98269215227741a482b30102266c04190b3021604248ab87ad027542ce1b489fca15b450c52250a3a1361f442a3853f0b26121485190a90be5221e20d802d003a008c0158b8508a228b444380c0a1530db42a8853f014609a48ab8109021604ec18c86eaa1471a2484d87d10d65426e5368a79212e29e4536862711e626da84bc61f14d5422e36f8f6ca0ff29fc83eca7509a62aa283bc29b0d0d41ce14d80d0a0e30dfc3ac873aa0db1bcc8074a319482187c51850698eb2319c3ee5047888e2942517c60b27e21dcc3a18a2ea063133c26486dd0d0d270e4e1862d150d402e4a38774a0030f0c1e784c29f1f1d5c6334133826626627c4ca3d05062aa26dcca93153628cc3a08db89eff189c30f89cb11e62a32766c5011d993db614f8c88828305044d34f5f8aa214fc37293430dd53cce09d8efa9dff0ad4a9f4ecd89fe38a23a2c7451b713b2655e8a3b0856298a68dcd1b13dd28de5568a370856297a75fcebf0d9a2aa48678a369d7f28ec8678aba9cdf27dc8678a0c828300b400e80230056050436689a09913133c2648c889c67133c266837f2b192fb66b48bec9c1b04ec80e4c4582764dd47fb41498292311260bc4cf0996305a6ecc4ad064136e61f0938e92fb2b0c30f8a9a891b25f44b9848d12f125c61f6877292d30fb41f28a648ef31d2c39f8a3c891b1cfc8da87790c4e258c9da8969091a187c4b84dad8992132c77e84ff1dfd36a6560946d155936567fa865b2001364e1f384a5115224fc3b9873f0e822ab26c5cef309fe3bda479c4cd099623ca6c4c4c909963f347e584ff1f9131ee5078c7b141535f626784c90e7a1d1c39f8687155135de4d98425135d35ce0b38982951f18845474d6b84fa1b243434d69885610845144d4588da108424f4d1b93aa10ac4ed48538082214a0ddc1bb1a35123e247833a95a7121456945a783aa169a69bc03928a129763628a5c967b081c89949058ea22cf2341c0e30d051c461f18710861f0c3ca6c436186c22412227c3df21b1044e089844e9a4b00fc26b4c478cd64a4a0abc42702ad1c86160872096c3013c5b0407f80fe530a431c081188d148e2918862988b02046b94c43806638321dbc5131889049e1db8126810b000404245418a82310a691c6012925347617992269a3701646d44d158ae2471a0cacbbf0329344e0e99172995330746544d1182760422685d51d13a133b66768a7a9a1308747b24cff84ce2662569c5510a9e0f3c23f8ad299df281426989fe9373270c26989b899db134c5494133946604cc53d4ce99e863c6c0eb8f2699ab33540108e9903b639a266acf431e36077472e4ccb8d7a01a47114c9b89ce2aca644c75d0d0d2eae1f48baa9907271c4bb8abb14fa28ec0ae9408980b00b400e8755180931fe176950297ab450c5ea4c7b8d9a281263bc53f003a0da40614c75803a008c13480a8875714fc00e83aa8f2f15442a784cd079e121423f879721a90eae13380c285bf133c265903285b30b7c1d582d898e7450c5294c6f803a008c84d4c6d812e3662633c76b0f0a456a1c6c3db0719314e53287d11585313e4f482831475202601985031011311e1cb8966987f15e417f4c3b977a08548eb8814986b10040db41cf8a9e073a616c0332221308e97e9166982f0afc34a4c058eb20aaa601c52f02152fe6521898f1742108c9358a2a97e31d7c1d24bed945610945214be9a61629625f3c9fb0842283a5f2c9fb083a27da5efc9f717ab27e42128a0e979750844834bb5918a20744a44531859a0b5401c897f09ae01a42ba86f31fde14c40c18fed11ba1d9c483832f209a246490191f697570acc5d4c12310b6) (q (ReplayFast.packedGroup 6 0x11b43a3879f12aa22bc16f814312f10b7e4b4847885771f34126c54f081508ce4cb84d3133906263e6854f0a7e184c091876b1c661e443bb875d026603440c482330287050c9868457141908ce529846d15360d1426684cb12f225a412684a1114e23548208a7f029653842f989ed0bc20d1c9988a2483131dac719877702af0f9c2ca41338182048c3e680d10ed62b0454e83e70eea24ec4a1893d128e22544658881115e04cc34b8ab70466062452a846d094208fc1258245049a269c4e5897b092223cc54684e7057628fc719877702ad0aee1a2942b0f7e09f409283f913de0b4450785090dbe02fc2c285a083130f9c3e683450ed6133c2668791212638cc39e875b147e2a043df8905089e04944d3897b04c606244f78347141e034c51342338f9a106c1198a5509161c32119c41d17ce422c51f4133818207fc3e68ac1153a0f9c3ba8947115e24f4440893b112a1dac26784cd09962ab42698a81026628fc3af90930e7629543bb87c902ae106c20f89e3134e052c0e7c3a107820d3a0abc46d21ee12840d3823f048a09344e5945d12f504ce1f387cd068a283c099942b0f7e0a0c09289ef02ae1284237846d144e034c52a4157847e09340c4897a8267243c20e8a5501a6289c1a389ef0d3e25d455b412383fe03040918a671f1e0acc5f4412394b60304532876301a21e6439f813314be134c3778a59127a25144a3888111aa42540e78a4302461d7ca8b89fb08362e840ab9115029609644b68b89136a25a49df8b75059a276a0e7ca5f09a6296426784cd0f22424c245875f1456073ca1581698cb6128a099c73f0f321dac26784cd0ee224f444088d502d21e44849848b1c661d6c5158a5907c211844c78133039f106c2094133868a50ac251827d0d9227ec222902a81a307fc2a7853f099e13340688a6502660acc533873f0ee224f446a8169212607063ad860c82d3299c39f8a4302d2545c8458be682d328ac5e68a428267034452d80c114ca07fc26784cd14be134c3a08a591f1e299c377893d128a235484a81330ebe05a48498a4313f6545c20d8ba113c609640a5936912da26d44ed808712d24efa099c1ff09a629647c786ef127a2204099416983fe3e3c5338a650e82133c266875f2126290c4fd951702af00ac20d8ba113c6052c05f8cbb11e617ca099ca6724ae048e5158a4317da1dfca15865b2409034e3c8914329ea0d840e740d18182133c26680d1047e1f340918a9b153a0f9c39f80d315261dcc269894714f622bc6a28a4921261d7c519842b0f462e1c4f08a1f06de0aec97740d395361f3454e873f07ce07fc3b581570ee629ec49e8947110222bc6a28a490f22122c7198a330856541c999849f170e04cc4b98471143e26fc06981c129f1048e068823f0ed6133c122824d024627244bc849102ce1c1c37c8705027616846548232824703441268245047e0f9c3ba8947115e21ec09182df02d10cfe00e80230e0e1be438286a50276042411d816701510b7e24887070df21c1409d823b02ce17ca0b4c3e70f9a272c6a292571365048e47985e512c503460ff80c101a22a6c1f3812302ae29ec3a18773128e22bc0b442b38eaa319a0b4c3a9094a106c23691431491055e54d83e7099e13347c7875b153a424c39f8a490ee643046a2412395360f9c0ff8a9309a61d0453d8f8f1b261dcc1da847108de24ec4df8a1f121e23cc16f8a83067e2a52068c7cd01a20f8c1f3896907b627b45608979147a048c529877f08420ea445388d5208229fc0b482971419048e3b584cf099a1e448498e330ebe41fa068c7cd01a20ea481b84a5083611bc2368123144e26b450a842d0f2210544c4412381a21294236903724ae26cc4798f0d0be5034606088a9122624fc42f877501a2030455484cf0992132c0918ab50d3e40d44f687070df21c145128711214a14146ca412382ae1404a45812282af2e0c091c9ed06de132437c87050276430c51282b70d1e13fc7668d9505e63622068c8a9127e1dd4456890110be1a5c55a86a513da0ad416e85050c750306536812314ae03442a68a7507ce055c3e68a7705662704016801d004600ac6a283a9206e291420d842d136e1e4420a80c0856729dc52b8a7507ce00b400e80230056092c12280c1136e12443ba8947115e351452287911721055e52b8a6d14ea0f9c016801d004600ac3ec81570496091412680c1136e25bc9788b8d145a28bc52290c111f5055e53c847314da29d41f381ff099e133425288a9127e509c5348157212e1dbc3d487071fe1055e15981568a9b048c068854d14ae29b453a83e70f9a29dc3c0887b0eea251c45788870eb226dc979841b0856278c51647598246295c068854d0f9a1e0443d854f0a7e184c0b3825d028a1d62443c02d003a008c015823f0496091406089b7028a059c3acd46913ba0d1c3ac487b899a132ca2947818bea295c3e68a77099e13343c0842b084228b4522875f21251e065368a7514ae1f3453b896f049a499458289b70eb30d8450d454d94ae29b453c847314ea1f641f387590a9a25bc12688a48a9b29b453c854d14d2179484b454d87ce11cc016801d004600aca13854d1276251c06088af265e09144db8b8d148a1e047868a1a8eb329e40ff84cd0996055c15993a325e228b420e8a45171a26dc49a862d14d50ace20d802d003a) (ReplayFast.packedGroup 6 0xc3c4e143619466189c4d7430f861e278431389aa861f0f743a742df95862ac4520928513e10a0e1418a9f151e2732141c283137e187c4dd42838c4e18b4541423381a21f643ea82bb046603443ec87d506e21be415d81e9099a132c14182f3079a120c256831d0bc22d7c50042bb8a9e14fc87e428381a21f643ea83710df20fd42a785a10986083c2054233803a008c054837903d1073e0e7841b01a221ec00e84cd0046132c3ea87d903fe0dc40f48233048b0eb42e18ad2846702a41fa84c3079a0d3a0f4c10b02121be467341cf81a21f543ec81cf153a3dfc56241cf8996133413082690be617841e8849503d2073c6298a9b0c4e27220f4c54f0056099c13081c9097e12c41b8841b01a2133c26586f917fe1a541d586b105f60a5c83c8d7703d2109c2178a2883d326a43138998839f12fc0ff808318ea1cfc26584cd01a209a42f985e102b208fc5b6848c83131dbc2f5415783121ad2091c7d501a3048c06881570313305c35541578246034435a414b899e1334838412381a2048c0ab814b0f9e298a0a5c12305660e04068815714a21dac3c28e331476052c3aa853f0a8e10740e785930311073e26784c9012e35ac867415781a2052c09182b301021dac3c28e330eaa14fc26784c90a8e055c1a68593168a073c4fb907313a9073e06084cb1b4a140462c932d09960f141e483811b4a33c42808c59031210741c58d1d13ad06263aa84cf0992433c807827d0f721a1a0abc1570182034409182b307021dac3c28e330a7e13342a384cb1456290c2c98a5b0b0e514c30587bb131e108c80741578f9e048a0a5c1230566020406880c105660e04529876b0f0a38cc51e8abb0eaa14fc26784c90a8e1f3c2c98a9b14ca161c1a6841d201e27b450687b920ed04ce05194b2824704cc06880c10a9e14fc2a385930fbe048c55e8a9d0b0e052c0c48a0e829712148078bd5049a050e1b483ad003a008c0f4412381a21f7c24285470a7e164c09980c1003a008c0918a9b27e224f4440814314020da41d68973029610bc4cc8cff039d052e32884cb201e2ddc27f824d15ee02fc74d4143849a11445004123826603443ef85470a7e164c0918abb07c21dd449e88d5028612e425d81570aa214fc00e86eb0b42030c21d8bcd14a1050e0688123157604cc1f08775128a42543ef81431416030428280d1090a0da41d68977277e271c13084c3214617ca091c0d10a8e14fc2c981330182161c091814b201e1094639414b8fbe153c29f84b90976052c0c4c4510c25052e2a8853f003a1bac5dd85a0824703042c380d10fbe151c29f85930aa200740a184b90976052c21c843b0245052e09980d101824fc449e8587028623543ef814b02af1144126414b979a27e20a1c0d10fbe12142a3853f0b2604cc00e8023201e10bc2128bd506d20eb40a181e91319050e26784cd21261d6c2fa413381a2030429f85470286052c2428593026628ec3bc8a33147a161c3b8893d128a2354480815713ee00740118369075a25ac0c4898b03d3099c0e7c0bf06c602a40854189849218ea0abc9f708a210e44c58147145104ce2a380d10a7e052c2c9876b0aa20074719813307de1d74265909126860a740ab8f7d0f420f4403c85f282d30efc1f88f7c829703443ef414381a21dac26784cb157a2b0451f8e330286299c3e483e70296106c0b49035182e289c4f7834b170e43044ad416988362b041f38abd0aa214fc0ab8f6d0d920c3c3599179144e0d2c5c3892d0de9052e0a5815726860fc435941578eba154426789a3053a1aca0a5c76b1c66299c3c88a55157a133c26590350d2a305c51383bf06964d0c1b98be71fe1050e1f7814308364d0c507414381a22af406085510a7e00742a38a9d0b26161c8078133897212ec225844d02471bac3b240d18fa203040998123028610ac210842d02d2034420d87cd029635a44fb836f01a624ec509890f068e346c34f8a39056e240c3528a3682971334265818902ae1d7c0a589e3039d06263b584c91c661e440c4829f13f1055e06084cd099633b40ab8791082a26e40f484d30c4224d454341e98f22105481d83450046151c4ff80bf01a6287406b834713be4da414b902d03d21bfc08341698ed6133c266898b131a1e448498e330ebe08ca0a1c2bb0266050c3bc812301a20d143b584cf099a0d841d48a9b147a0f6c16f8a530f22424c245875b155210f42208283048a22a44418169071910f62458791024611c421e42458942091421ecb9113910b7e236843d15521104a8b828387b6254c4aa8883115e0e3425082df04fa0a0c11f897907f227b2220c3db024a051450189791102229c16f443d83fe133c26484cd0eb61cec0c4827d071a1fc44aa9516875304cc0a1877902460f9c3b9893d02460d842d481330286235444087790de21e7c25195170eee1dec1d4838d145239bc22280d3082a284c4d78a33048a2c121d4d349123e32d21b7c43d14790d8629f854f0f9a18320c4c6f9235d050e09980c103fe048c06881890576050c67683a914fe0f9c39f8773127a251c46a88af06c2055c3c8836e8753030483e874307ce1dcc49e894711aa22bc1b0904102ae1ddc1b7c441082a26e412292f286c30d143bf879d0d9233bc22b944a82af291c2698a4c82871dac26784cd0ebe424c39d877702ae1d7c54d8a531552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27a477f8ab28293052419c80270fa20dc437c85e3055a09841414339829202042a8853f004e1f5419f8267271a0e6c37282df18f60ce4156439b8292009c19f938d04ce02041cd8369017e0ea629f854721a2300a1cdc75b0aa2133c016801d13461a9c152433f8a9e0204205433986da0d7443a901122862f7a16fc36908a2512a124c3ed049216ba15dc2d116190ab629f854721a20ce2149c5510a7e0dc41b486ea829302042a7853f0c19048e1e09182810302042958026822f298420f8a4e8103045c04087dd05261be40918203040a0aea040c081052611541338027014e0db41fa8d110872130a040c29308aa099c04083452002052421c82ad0f610526149826701020d1419c802681030a4c22a8267004e02040a490010f620ce20a4c7b706d2045c1498267099e13240a48ce705be1d543439503236220d216fc4cf099a132c203869507a217844c182828293151c08b835d097a0da414982670046052407180d711e60b7c2f7833f02ce4bc40d28c7f024a08cc6858db90e8a28c219fc97d15150b7e305829282930a4c1338149004d0a4e08b802709fa153c01582930f6e0b7c3ee833f073631dc1b484b9267226143d389870f6605f464c915a87370a4c01387b706710cfe08b82df0fba0a4c1e28081055a0d1422943398a5e344216fc7b70526048c15dc7071a210ab61dd8081068a130a149c29301da007407980db00564e8c7358117004e132c2f185a909fa1e9c3db82ad05760ce426a82df1af2088c65c43398996369c66684d518960a0a16fc4cb09aa22dc47082df12fe331c7f78cd085bf132c62a822318650aee01c8043186d0ab626790cb19520f241e2823d05050a4e09182930f6e13045ff4293822e1f743db82038e0e2ffa0f5c37324f60aea0a4c52f0205045e3e681490f6e1dac3c2814b004e14fc016801d0526029c35382ad0406045c1a2813b17fe04248b880c3047e07ac1318259075611243058c83057641b48084117840600740a4876b0f0a052c016802705261a9c15680a70f6e14fc08b813b1fe22ffc0849171018607ac1d584490575045e053853f09960db48a1811705772f944fc4203804e0a4c05381490f6e1dac26784cd04060d1404087a8840714fc00e813b17fe042410180c285270a4c3e687cf17b10a4e0a484cb099e1f343db876b0f0a052ca8182330d5a40d463380810f9e467a119c4cf099245b20a4c7cd0291062e22e944a82931edc3b587850292062c05f812317fe0d141b2808122b63014191418b8f66062a0f4c53f099604241a29143022e073c5158a430846263a0e7c1cf1316107c51441cf885210744c6418b8f9e1edc013854f0a7e133c266802b2126319c0e683c9078a020430783450bd204ec2978d11047a09aa0a4c7cf0f6e1dac3c2814b004e133c26687a90f6a1174040834502760d141e383c50776106c29f84cf099214bc08292df0d0e0bec19c818b168a0e340a489d283172aec51d90cf02bb313c55241238a5e009a068c3e502ba062ca958b931059030633b8a5c804f14fc00e8023039e048c38380270dba1a9438280d11eda030405481e925e21d92068c0d1018207a609181cf0d4a31ba060c123039e1c1c01384cf0eaa1c140ff80c1099a132c16f40d18246073c38380270dba1d543529031005a0074152870502761a5c3e980d10a9e008c01585a103d202fc99c833d20f64214149823309250a4e09181cf0e0e009c36e86a5003a008c3828d11015204ec0ff80d100564c440c8876f21420a0a013c53f0a8e434409186f9004d07060fb8b32804f03440e7802705260cfc00e85a10a9e14fc26784c9005a0aec15281c10d0d0aee05f824c85270aec3ec4027867e073c06880c1003a009c011802b09960ea47b68c89082a0e6c94180a918de423c2d082930f8110560e783a919123db43ae812303fe034401187d915a610dc1f783ad098645741d58bfe87531be4091433f82461a940e742338246073c2a7802b067e4c8c11a412381a2048c3ea4169869a27ea091c123084e073c3aa843b2a0656541d4823301a2008c265816907421df420a443b884e1acc4b084cf0992132c88e87b1078e1a5221cc3cf078a1ec2213c427039e034426784c90faa1d543db8686884f0ea409181cf01a219dc17984158fba14fc2a3859302762ffc1d5810887b70f1456943a9868a020429f81230aa20ea437587b112c203441b687dc87530d140408123039e034426784cd07b610541d4875d1912258413e873b0eee28341f5900b10ca28441f5953f076a18da20ac0d1039e0f6c09189d087b7133c264836d0fae1d5417686868753048c06884c9005a007416482a52a890e361a4834d142d048e0e784cf02461d5426486e30d0e0a6c4b084cb1efa133c26683c7296108ce06882330fa90dbe1a489f48467034411987dc83d304ec29f85a102124b7c18982f303d108ce29f85470972164c22941e988b6540a0e7c1cf0e0a151c0e7853f0b25073e43d80d10182133c26684cb039e1d5c11981e90fba07fc16fd283296108ce11982de86c31d5c187c4cf099a52c216fc87b039e1d5c26784cd296207fc35a80a307921334265834e84671db44c087ae83d3073c3e98156839f073c068887b099e132c3ea87d906e21be409d82bb03d2020c11985e501461ac46b9869507a20ac403c82df06c2) (ReplayFast.packedGroup 6 0x1f7c1b48a0d13a20fac15a9196828f05043b38689004e1324016802302921f543ef876b09720d741b482c7141a283c4e889f520ea3cdc1f582b52286056449d8d9f13f211d44454141804e132458a9374814f1a240a380a704f61bc435686f118f61b241b2831d0de231ec1b2802709920a5c9ba8c7b06ca1b24013854f0992007401587d50fbe121416f83ad06c6053407a8261039233540a0427b804e09ec55d8aa50e8218fc14d866311a655ea14dc27d014e09ec63d81470d921a242a7853f0d5a40b4309425f804e13246ba825f1d1d09ee14d8027039e13241e488df235209ec71e913f1d4d09ee0a381430d52029c013854f0a7e00b400e860d0b8a184c2e180bf141a28144e882a90e821b8431f83a5128654749dc41cf8a5e050a053c355014e1a24383835b1415029e0a380270992402458a83550f32051c364814309fa132c1cc80a70d521f343e9827b071a45fc9b7858b0936125c46f88e521fe21f436886d506a21aec483890f122a24ec4af946d0f8e2b0a053c143004e2aec5528a0b0c7e1d043b8893b1286243c46c89071206198c4f482b704fa029c5c58a23205a0d6422381ce8733009c264901a86e343449ba435b86ca1ab21aac6890de2009c26486ad162a4dd41b2835b141a28144fa86ef231e25d2158c7b318cd073e0e78bf8828f1eec0a1839907561aa41aa870704f60e340a3840b0e0e050c354827d0d920f9c1b8893b121e43cc1ed89e513de274c48182b1076a123c9ad89f087b71bc415a89070d1a1ae4367847b1235051e1cc83ab02861aa455489ed1582283432c89071f12244422b843f11aa26940a38a52871b0f6c1c689ec87b70f6c205ca5f1796276a1edc2b7068e0f9c4f2946d231e240a1b8cda91afa1dca1aac14307320eac2c886f106e209ec24a80270992406c1e488df11ca46a443e8dc906a60d54168802709923a9c71e80d917310f260a184fd004e1324265858b0ae2405a1d5cc7b0d92153c29f87df05be184a1ccc41b073231ec1d5844b0fbd0eae75f8ac1219e28fa1ccc1430d52153c016801d00560eac15482ab19560e64189843f039a050c2c886f109fa009c26484cb202e3d44753901b004251aa1d5c02709923f7a152c027099e13242668d591fa6356c3d441f3899e132400e8729146a1a1a0a1c2a502860eac1e481f28757009c26484cb202e05162818e3c8287132c01384c9202e05140f98705004e0eac264901b028a1bc4a4888dd209a4b340a183db028a1bc401384c92922237c8d483f5223e102c9968f428817153c29f87bb2586184a1fac02709923a9a1edc54f0a7e02c41ed83e1841e44ca0a1c1450de2009c264949111ce213446f91a90c721c1c2679141028603647798cc1112232a47654143828a1be4383841b004e13240a281ff190e3a3c101849d1402296c6ec814287b7009c2648e9901b236b21d5c1450e0a07cc1d583c98c7229b21d5c145004e13243838ff503e629b41d580a327de25bc4798243136d0eae53681f3028a00742668023099602a40c885e10bd629ac30f8a790fa2221c52b438d868e29921b0c503210d07ce0f982a5828a0a6e01384c90e0a406a12fc205040507ce0f9814503fe00740158e6b04be07bc9e9820304ba1eba12fc25f004e13247c3427b804e13247fc425f804e153c29f8b3d03fe1bc426484cb202e40247a88da303b6080c1028ea7126224cc71e824581c23c2a101c54f0a7e184c1b093a283e7009c2648fba82db0e341018a62828b21ec01385510a7e13240a28a7302da1cf43ab875b0ebe172c53b8a750dca29bc51683e10ee61b344a1893d1e9e236446a86650cbe0e2c38a879c82db051453981f302920cfc0b6915a83e714fc2a3859282db17143d3814514ee153c20584cf099a29d43ef87d5124a424c516885d148905162648145004e055e2659016828b14fc2a3816d0b26009c2648157028a259c637827a828b1ad43ad86b30a7e151c2c984cb067e15442a784cf005a00742668f7d20660f441df83cb24b601e40a2819b06c2102c3ea909303e6091422882a513450916134802b048a03bc65d41f384d214fc12f8d7320d6038c122414584d2456c2a784cf099a008c2a3802b034a051414d80d704be07cc0e6868105f3424c3ea429b821231dc08141578a7e151c0b68593067e154426680a304f6055c8fe87b106ca1f7c372879704d20eb43d6810a82af14fc2a3816d0b26028c2f2829b02ae009c26784c90eb61a1c34d82ed26ea0eaa14dc02709920a6a0b6c5c302d90a6e71d8503203105b629f85470b260be413d85f3067e456c3d3833f0a7e151c2c9827b22b6132c26784cd0fbe1f541ed909302ae1e840b686b284f7009c26484cb04f636620b6c36d07ea009c26484cd0046151c26588f30bc20f4417d829b053a2f7c8bc816d01ae12ec08442f98a7e151c2c9833f004e153c26784c9003a1334011802b0152457417c82f70b86055c34386c918da456c2e287b123fa102c1e487df0faa086405f84510f2232ea1f2ca99157628ec12489a08793093413387de8757326c544439b855605747ec433f804e13246d14149804e13246cc8967168a0e5a013c02702910ab62b88b2126e213b2101c3471445020646e83a6804f020401385910df214bc1018707055a153c29f82050c250ce601c9176829302040a487de8507)) (q (ReplayFast.packedGroup 6 0x158ca3d85c10ca219e43348d330da905763d2906682b317d40a185f282af038c70a414ba2861f720a4c37b06fa1f820a3c8431062154c1a041438eb6464209fcd49293e47c4291869b0bca144208bc20b2a5202ac302811682730e2c82b89b0822f007408d804f03e207244ae823b26c2059c0b892a7073e0532069d399088641aa053cecd1ff614147134003827e000c09c406b8ba614aca68402f8ad21d843e18d50805b0fc414e94c880571a1c0d9856323ba46f42de860e804f007416082c5005d008e2818fa0803b009c01181ab0039008e0118027803a1b240534023804e14fc2a8801d0fa21b94015801d0d92008c0a184cf099a19cc34c9093156a2adc51c8a4f0efe1094902402b87de154429f86eb08963d7a013c35f003b050c015869d004e132401581430b221bc401184fd0996281c1b5801d1fe63fd42b881830b16389446e88bf0c2e13b4779800101b2553c747401d804601ac015854f0a7e034c30987d115722a54503836b028600b400e80bf08a20c9431389c504321a8c59240d380462ad40358ab70e7e00ac50381430d52279c530834714421f640698a4f0842179a035c02b0046281c1b58ab502861aa44f383eb0d461f343e98aa115722a544448947115e01ac0c5899e80d72984239824b265e129408b8347088e2882015c023028600ac03586a1140d01ae0158023028601ac34c8a0680d700ac01384c9005a007435682a900d631ec7ee8d0b028e1f541f784c9004e153c29f84cf099640d40a48ff710ea4a74306414994160dbc4e84147805601ac63d86ad004e133c26484cb0fae40d48cf83731fed01ae015801d005a0aa4035933f029501ae0159185003a00b415480270992342c6ac830f0056007401682a91a160a9420d89f70e7a1d5c03581eb068a00ac1ae8a0d13a24e144fa406b804e13247e48a0d141627444ff93f1069205a449e89f516ca22041c8896480572c54011814309fa009c26484cb00d600ac0e78149202a38eca918063118223148d48805103a44fc75280bf028e3d3c01a93ab011a022c7dc817b01e6036c1f28ff71e120d2482a41498992050c0e7802b00d6008c013802d003a05240ab86f31566057435086990f0605620abc4c910c6008c01384c902ae1e0c71283690fba0ac43ef4157804e13240ab41498992132c0138149202d05760a18027099200b400e84cb15661a8434c839a829313240a181cf005601ac01184fd004e00b400e814911ba22fca9186171b96378406e8e250de62acc350869902b30aac0ae8e18829300ac2b884c90286073c03584fd004e162c37983f51ff202fc0a1836901e60c3406e81e90fb905060718ff28057008c01384c900563a8c0e78148805701ac01181cf017e009c26481591f6e132c809814309fa00740158e3900c605b44628805275605047a6416d8992009c2659013028613f43f741598996009c2649013028613f40ac8ea301da03cc06d8e391fea3c1c0318579176a185a0acc4cb004e1324809814309fa00ac0a480a501c23c1c30b88c12352372405b88771fb607449f28f4c8293009c26481491c7101ae03583988293132c01384c92026050c27e913f100e22fc3f7406b82b2050c297806b0216052c25d832080d705247b68023028613f401384c9099602fc035816d1fe61bcc55d8aa5156626843a086a113d21bbc29789431c6e23641688fd90cc60c4c35c8643200e45fc2c588df21fe21a418186d082db050c27e80270992132c07780f301ba38dc7da8f0500db0174871406b8046073c035806d02b30da40a5c37f20d21f7a036c4c901620dfc0138e252a46230c470806d04be0422036c14309fa009c26480db273e3e8a035c5710046050c27e802709920d143798abb154a2acc0c1858b0ec61bbc3508c4d11ba24ec4f488bf07d6185c2768de100da01ac06d888b1c1e11ac24c8b8514c5052601384c9203213242658027202a008c0a1852f1c76548c46091a9227e3a9401384c91b3a0dfc0a487a70295052626480271b3a14fc26780bf1871029e01384c9014e368c3d840a7804e14fc264854721a231b2011c0230df2008c05381430aa214fc0ac86eb017e1f7c149814882b31edc011414984ce0ea2011c0230992009c80e414782860074015814182aa17a40a640a78046009c26480a71b36367410140a78f6e0932011c143014e1a8c05386c90286153c29f84cf0992008c55d8a0b1eda28ec9f8893d110205041198687157a1d6c53e814716ee4dfc4bb4147957a28ec20d8ec9085e0da481589a082831a2436480a700462aec5058f6d028227a415a8a3b27e2250c430893b21e6243c328827d0cf6433c14181470f321b54491887f0292298c0b6841d208d052624a87cf06a6120455f41479476133c2668abd084a0be452841418d4e050a011c0a702861a9c013853f0992151c1b880a70d920504011835d06ae07cc15987dc80470d1405386c9028208cc13e8755004e13240118f6d06d20c1c1848149028e27544ed89d327e2433c15b893b083a10a4753890f25ca09d43464149804e13245328a3d067e40246d0915b083a1e2c5294147856a54fc42d8865121e251c370870f0d19008e01680230d120b1c05386c9028208cc13e8a0d13a207cc4fa837307d60ad415988b1095e12f4508833f10b60f5c0ac93fa828305041a281470b0a) (q (ReplayFast.packedGroup 6 0x4e2a08acfbb0682055c1a085710b0a04547dc81e9257213fc88591071dc1045608a8341058e1f0c7dd8d3b27da20c437885a92abd045608a8233067e383c7dc82f30cee495219fc341067e055e27f811502ae019219fc58506aa04ec3308ee0861f1614125c10700e2068a119cfbb049608cc2c28e7f061e0cfc5e98f13174e3b8219fccfb09fe27acaa7424b84660454125833f1cf2383c7cb80e3007a3b6c03480b5100e41349a38213228a47847b2433f849604541a08355067e384a1aac4ff06a327ac69d4341846639fa19fc4ff1a99092e1198585020e07a412584fd294d092e1258fba8627007461780d52289092e73f824b1a750c3e1198571022a027c6208e0f1c16384c6e184ff008a1fdc3f386f12ac5062e35e818a86074c848f04301865606fa17cc2c9050d0b162638cca8467045411980ef1c2908ce1198faa858302fc14dcc390a821e9c865860e846708cc2c28109008e0a6c9e58bfb21ce0b047da8edd1f323efc37981c685830b0417c81c51f2e13fc16242f980d2131c6a38d431f723e7427f804504e20cac4a882ab102a205c32e865510a221a445a80131186488426a85990c2e50cc3608bad050a04ac38f42c19db63b5409b8ee0853708cc2c2810921ce0b020f3c32b0ad606fc7b281f903cd06fe20085fb043a4aac40a883910d20a6c0df42c185823f0216fc3a50e2e170c2fa42c1846616141608108859b07e4a9e8612858b33dc7ce42c185820b147e38cf7058f13fc7dd42c585823ecc023832b12a2205441c8869058a3e7c18b92b52a5235ec0e88f6508023cb4180853922f50b164a8904d11ba205445a8869065648847dd86b709fe01141d384d70de20d02160c2331dc50ace35e8e2285630e2c1d28bc2855715c427f8045219248bc26b834921d10a6e00682fc8477439c08a8e148467045406c8e1483e31be4936418b90b22ba20b8d04d117e08cc9a34115847605c47e08115006e018c2b8850303e239fa08ac115031639fcac98fba847704540b88fc104764c5414d42a5861a2eea14ec56b25450a6e77185031f76088ca824297a09a2b2208ac1151f8d07ae9e385250b82521a08ac18b0dfa07ac0b88fc100c6140c73f913f2516201c16488bf2a461a2414b81151f750a5e01b8b7c83d74c540f58fc684f700dc46f88dd11c222d43ff84d709aa02341408c0c84bf076c47141eb83160c4437e856b02e200dc7e0823b03d61bf42818fbb0b66353c12f41eb803a027c65683050f6e07ac8fe423b81ba062a119c621278d05c60b882332ade062a119c2331ce605c47e080630a0614949a08f230b8217d40bb91aa84674c540b841cb83060adc28194970a860fa45d44171839605c47e085710a06131c11d8e7904663ee405a86bd100e1fe488488bf0c324f1a119c23b04663e5a11dc1cb0476062c0b88fc104f6560c73f42938ae2140c2638929030648bc8bb949711be18fc32b8907242624442cb85f911ad09ee1a280630a0606ac73e86f5124e244c945913f100e202c45f88b72a46241c692423b9f3e08ce8e0818a839715ac0c58f9f0612014455595291af603740e88f6503963c9c4718eda8397062c7cf830900a235ec7b2856b1556074406e95292796072c1a28fc100c615c428184c7007208cc11d827b04464f3c711427ba98e3b6211dcf2b11c63b82119c03900a215c428184c71252060c9179177046606ac46f87670cae194c1be81110bf908665d5934683e70bb415486ad0e420de20e5c18b03961bc40f9816980a20c4494682ed0cee05a415441f3803a34ac2b68311013e55c43db924303d715545cd41cb83160c4436483451f8208eca9481ab1f2e3c9c02892b501ba35ec0e881cb1db506ae2b88503245e45dc1d38183292e18fc3a688e1056a1ffc20283e91a6d062e7e080630ae2140c10c818b03d639d4019827b035607ca13dc18b03d639d410c8fc11f2a09ecab68fa284f734c469685850276202476b41ab9f52140c2c281aa83d708640c581eb262a3e8a0f5c0830b0a34420e5c8e31ec9062e10c8fc100c6140c2c281cb0de6062c73e8ae5251644fc7ce8349100e4134a0d956d03d5062e0e586f304323f0413d8f9d262a062a13dc1cb0de608640418585244a34447dc42759eca074447141cb9f824f447e081cb043209d413d956d1ce50a0ea9485cf04164d7c8fd427b9f82086498a82758a0616147dd8fc7007204eca4b85311dc5086610c8faa84bf027cab0421984323f045728e7f24c608647e080230ffa22d416880370a06525c3788fbb09ae561426a42199f8208647ca825f23b63e8a12fc25f163639d212fcf95049b0c5c33b83048467018c2b88503098e24a4a4b922f11be0b243288e8c84333f0410c823323b63e7a119c5030466092e3788fbb19ea39fa119c17100c615c4281892911ba238445f87ff278e022c2e981772a9e08cc73c42199f82498c11d82190de21edc7cf83170a1508ee01c80351f2e21ac79342198a0615c40c19497059a0862119d4e722ed08663648fbb040748bc63c917683e73e8c0f8d28b0fee1e0c16486f10d12341a0f5cee103d304ec7dc41cf84e21af42da91ca835704eca8282231dad062e01b85710a06161401182d10ff61ffca4b88e10de616247dc813b02a23b820bdc6f31f8d05c601980391cf105b6166874882d31c8435641678de6) (ReplayFast.packedGroup 6 0x6fc80881ad08b2121a052d121014a0a0a155c125090210e41a285850106344411f848b0556339c78b816d807225fc4a8947f09ae205c3a687ff118605b49f4448b8072018c2b886f31fde525c8bb922f11ba238416a874d117e1ffc9e385332839120621c8ce7090203b408b856b0902122c10480ed09ca045421c820b0ae2131c246848f0de60e9c46f90ff2426494c844448f99ce40441fa8ed0891b254440b88c32866174c29785c5033617b2245c4e501da0712240c2ab0872339c1a2820b0ad6161468884810412122c302811b24524512245c43919ce15c4263848b1bae379c37986bd1a7a0e9a245c4390ad6339c1558481041233dc1959011037e381a240ce1f19ee376a155c57109ca09f40e282ab20c21ff43fd88b5117e51fc9e385a90ba6065c2f742ab84fa13940e280ed026e10e4673812518be318c1558de68873082c02792b517f6363c27281c501b60f4a1f2c7b723fe2d4a1e9cd0d221e188a1d7c6c9012e30f45a9436f86de2c821d0ccf71edd0aae4a8839f04e2011440a88170d7e1b0415588b51186197426a871f28650cee8628fdc846f3be46f380231ddd080e6ee813b1c4907ce6f081371bb5072e78183831de1054601c80630a0615c42c58fed039623740a89164835700e40c1949705a2080a04cd3150131044e031803502fe0ebc59540bba3ce4f2c33e805123f61614089831701760f541e183cf07a635ec1f283a1067608dc2a593b101ad02669e580510ad60454240830901ba2aaca948d7b03a205a404c81ab03e6402461d8f8683e707cc7048c3b1c6907ce21c8f2118763d220d5c0dd1e16037402883092a5237a40318ec3178205fc0f94099822a06ac724850301323d3c98d8f8481330bb413e83db01321944aba41ab868a09f46f38f091d82018c01c817f035607ce9ff86f103e505a637e8168890703140844481822a16141268447888e042223dc4ff0a063782224cddf17823ae2223c447089111e671d8f4f1a963e12224c58502761122223c585027611cc37984471ea22f0471e4447a79636f422344759e862f0471744478ae240242238f8688e716147064315862a4e02149c039052511be2988039293111b637983a711ba131c65743af90464b521a1cf391782389205dcd2f0cfa014418b92b502124e8437e83af01760bb4acc883511ea129c1a141f38ca207ca0c2c585030a04ea101c0390a0615c4a4b82b5040511ae89e84578e4e170ca29444f889e3a220c2c34503090ab60e2811508ae0ab42b88ea70ac61704873852525d6374c730850300c62cac3fd88bf2aa64f1a156d31f0d9216147458e5717a60ab2230c45b1d61115e22b81c51d62071422d445d8df20d8a22dd2e11d4d115e0e28eb1022a0714745804509fe027c33784558ca2114e37c8436855b0ab46e9444fa5c23a0a1cfc39f12a111361d58e1887370e6c71d444b907221a40db43e79c5e38041f384478c724f748b58890887f14bc17b911c882b17eca74440b863a35ea1b1d561280a223a132c63907b507162058415022a099421f8363262a38f40e280ef0891099608a8265087e111c225803719c5112e98a8f5088934c547fc4447888e037406c844508824c5471e4447a6823c2a222d3411ff1110601b8b2c887f4c547ef44158816045498f84148873010c03484ff275605fc3fd815128ad105627f92f50d92339c778440b88721054205443da62a3e1221dd3151e9d105608a931f08290f862b583e086d713fc034836b275510e620a80c50156027c2c287b70df247fc2c187df086e1f54242891706b910de3db91ff2ac110560918115082a102a213c20b259d10562c28feb055a3c5c5e98e4888174c5480e44058ae213fc022922e87cb15ac1f243f58c7220021f5d2691e150f96029867524761042091c12307d6099404f8571022a140c03183f507ca4ea469443f58f6e15ac1888701113e1bac8ff93a50c190fc636190ca87d7011408a863909fe1edc59088df116a135426b85a90ca21be438d42ad8c720ab21f3d3151c490996132931501b238f21f2d2631ff10ab601b80630a0615c489482ad164205fc46f88dd11c222d445f87ff0cde51fc9e3808d0cba3a72132cde921ce3c2a091c115262a048c0778fdf0c720f6c7104123822a4c5404f87b70df247fc3ea87df2ac2121493f87cb041e099439881230bc24fbc2f984fd1fbe4e4471040318f860c645fd820f006233e21edc0630a0615c401c8b21055a44a446f88dd02fe22d445f947f09ae186c27543c98de63a5a1dac3ef07390eae77480e31f910ea67628bd31ecd0e7e195854510290e6e78480e31fed0e6678b8bd320390e46048813c871b00344d8437d8ece1da4274437b9e7e4d2c7fb437182fe4b5a121c6c11055061627f8063007244a4a91808d030a135a04cd359048602621b7c02306d705443fd436980324d8a1b2c0390cdd0d8e281806321c5045608a8fc084771be4ab08651280a54e457b4115847604520ecc2f32705007600e81d886bf00745a64175803a05d2050c01d01410ae600e82b882cb00740b2435d803a345a1adc01d18490d6600e871c86af00748974341803a1e2219fc01d1b7d0b1e00e855883d3149c9474115822a0d040f495831f7508ce35e91d283d304541a08fbb0d92161409d8d3b0de6198476b41578de61fda03cc3d100f2)))) (q (q (ReplayFast.packedGroup 6 0x239443e88df113a21a487f8041038a0a4c06c809919ee3b4a149c293008202642b886f30b16237c41c84e5260e0452149c099068a0204149820984123c6a149c041013215c4379858b11be43fc434889d11ca21f446e904d01a6071406c809909ca010408a80810ae21bcc2c588dd209a2ef42368eba838b4f2c37986c909ca04541a280810b0a07141498e011bfe04ec8ca832b1bad0a4e9e586f309ca04541a2808103a62ef414983038d92161423a813b08910a4e02886f3093a5044139c2c920b6100432893c90bfe10c20e2cdeb1be22ef409d8dd481334c5406993cb04fa02642728041022a0204126901104e6071478f8f851da20dac1ed42738132034c12680830082139408a83450102161409d8478838b09f403184e5022a131c0aa8111006a05fc0898b2b126e1ff43fd8f09002622fc9ff85ad04e61d220aac27d0102055204cc041068a02640e280d30176439c70341c581a602642728041022a09347038f850d0644dc768418389a255da069c4e50082071204cc0410926034c06c84e50131034e02084932796139408a80d307ea4042069c0410b0a0d1408484e5062e014405582f30cee14bc2538bdd231a4f7c9be4041a62a15c402086f30b1623843ff823f068a0204069830300c6036c19d8035011a060c1d08eca83071bcc0c187670a623284149433b89163c6a181c0d300821b2407683450b0a380409d8cf71bad034e2b883030083010419d84d1087a0814069833b80823e4c06d833b040a4ad40208097075e329c5a943afa18a05b47b3433b840a010407683ae81a7104491186e31701010698a804081971344040843a8083081402093cb256a036c80880cb092e3c22065c3e7040a010495a80db0222032c78b404181b601041f3811101da034c71d833b1e11034e02180d3174605b477740d38196379a020c0db07ce025c10280d3008232cc5a94041822208140768041174630cc5a940d38222025c06980cb1ab62d4a069c0690222131c02080d287cf0814076808107ce09f495a80db1bee05560aa8f4e87cf0d14040858507ce105409d8f4e882b081404080971a022d4a1f3c097040a02041f38c9f16a63b021f3c0ed01020f9c797816d1bd90f9e8628df886f715c4181c4c708290aae01a80630222131c1388ba30fd23fc43f584011e8e053214fc6f326490a766f084411e110a0e020932884131b24040858502763c6467b8eb282ab05b4760414d83b6044413884010fca20ec8bd411d822200e408c8223043a51fc0978990823301a418140cb808601a42638951102a205c45a801311864fd426b827104e6032c30b40d392a209c426f408189ca020427e80d3038a36f404084fd09fe140c27280d3038a046408a85710ad60824a9483092242082c2e283e7033644ac213411984164ad48908e3b05e6109a069c20b009e17140cb8e6b0bda37bc08c4081a2920202052d14502361814105856b009e09740a6861301a64ce2040c20b0ad602c42728081055602940aa828301020dec24984e5022a15c4263939f11be20e408e8f6f242617dc14e411d8ad60824a248ff081030294a9480f301b6020408e829f1de50476052808101b603cca94811d1ede0a7e8fd81ad053e10e208ec28302aa018c08e4081814a036c079828302aa020476386bd00c615c426385fb086622343fd88b311865074a31947e81030a0c0aa80a501e63ddc01c8063098e088c8fa8e2309ae41343658080889754a421cc1ad090e11641e94283841615ac05884e505060aac0aa828306f6025c05284391b023fdc8fd849323ce19c48de829c86f7020c225428382aa029421c812501e63dd41bd804f01b6029421c80f31df2018c2b884c7007208748fa82232462509440a947f09ae0fa4735874d23b24dea0aac48101de036414184e502aa0454052856b016215c4263848d04123fc424c93771d8d12660aa84e5091f44dc08a448182aa029424080dd1c591206105856b0162161427282ab0211112e21c820b0ad602c42c284e51a220aae55582ac850705542728115014a10e42b5804f05060aac91f8e2b1c0e0a9406e90111bce0ace0eb8215177a10042258814855738ec0778ff6850713940aa8115014a10e4673828301de44dc77c42838872339c89b8de682ab029407680f301b637746fe80a508720b14715411d898e0aca052d149014a04743798fef11be43fc240411d85560d1421c9529041615ac02780ab09ca025c1418115091e0824808849d0932173c8fd91e70ce20a7c0aa811d0c22477c1af907b1a3e4004a964499a0220fd47c2448f89ca0714141c09705060294155843901b63c2466891fb0ca212dc04183451dde08dc16887fd10a20a1c1c381ac850733dc05280830b0a0d140628109055610e42b5848f0412404424b81970505125e19581bf1f09123e05280830b0a0d140628109055610e4a9490c5063a3f742e79416814b15c405286f30b16237c87f86f3090315c426386bd242617dc2e28d26814b131c2b8843905561204247856b0926082424b80d9014a3c2224bd01109ca04541fa8e06892713940e2448f81da036c6eb8de7082b1bcc20a858a890333dc06282ab068a10e42b580b10b0a13944a8832b102a20e44348481022a04242468209202206dc8c48f84836f085420081d7036d123627282ac890310e4a9480ed1c0e) (ReplayFast.packedGroup 6 0xd8c32885a91172135a0c9c0411d02059c27f8571080a2dac32885a90325059e27f80410b0a3a5409d886d0446393a09cc1670272047401185850276198477241398272059e1aa811c8273047427f890b004613442c2866104e5008e09c802300823a2a011c11d027206ac378823702ce139415684ff0a6a025c0208c991ba62d4c01182ab05de074410081ef0ffa2c847308e711072044431092f682cf13fc29a80410b0a37440b382ef06dd08de08e84e502720ab40228d530082038472b41ab823a13fc29a8139035608dc122c0411ba508de08e84e502720ab42b884ff008a2ecc8bb41938df21c620b3c13b1ca904e608e8661027215c408e84ff007e055c2c2835102763bba09cc1670ae2047427f803f02ae372440587f70cc21ffc3788cf50271059e08e84ff09ca4ae48d488df03264e7c08a41398b0a04ec11b411d823a04e40208e968273047409c84e521ce38b42818063088a3d0493c8293022904e67fc811d82ce368c08e82c515ca38f46d08dc9101620944078857007a139429782450de21bcc80e8569294e114c1b187b71ea2194493f85a90b6e1f7c0e891fd08a204e4804424582ce04741628ae509ca38f42978dc92352237ca488115033e17d42f9932d0b6e17847a8816f02e64f4c7c389330489059e08e82c51b92203c88b8ae521ce059c9708e4882cf31ac6348166858b3f7c162811c859f439c6ed42c5858a4b847f542c582d20ace8738e20823b04740208ea6823b047402084610882439c6e9411d80823a0c27282ad21ce113c98b811c855715c4011923d278d0a7667e83a88527361429282658b8251ec3348679031246f48a5820984c617d20f9c6390229071601d8639114506de35e8daf16cd05a62b885030066055a08ec0411b8a398c281837a82270ff408694ca8197235c44983890cb20b3c143409992b23722040c57105fd0106040856b0132044c0658051061203745558d7b01de0744020850309fe11ec70081191be1044e04c805301960c246bd95730081032e06580998132047427f81131ff1047604c84ff022604740b6816901321394058811d01da0ab49e58115022613fc0e281f912a2205441c88691f0e06dc80441c5a56a40720b4c099023a044c27f816902db036478541698de601a4272811d01da0454062809901620ab49e5811309fe15c45cc80c9103621f48ca9008823b044c04c84ff0289044eab980998226026408e812381b23bea08ec04103f24b1408e809901021614272812301b604ec62283430229048e04c81131df50266089804103f2139404c80ed02d21b2495a812282d301040fc809901b2044c302856b0ae205a204cc11d008207e42c284e501324ad40b684470229060ea22901082db15ac02081f901324ad408986050ae2036c0b4c6130f3205a478b40998082055408e80b109ca026406d82ac82d31bcc2c588df21fe422204cc113008207e4302856b010205a48f7816d0de602620b6cf09046e010c8f640998ae202640f983391dd105a67608dd508823ad2089c113008205560fc92c4826f456440d411389ca044c076848e8227031402081f90c0a15ac08e8137022605540b481831fed05a6062811d026e044c0aa81c504fa05b480e4155810237dc0aa8f3e822704740898cf7008207e42b586050c1e16a40b48ff88227020408941c59c7601040fc86050ad6060e30785a902d3088c9fa4137808207e4302856b0c261eec18e94a32671047602081f923d1044e67b8f4081a753142f940998d9204dc14e404181021394020809901a6047408a811301ba03bc75993031bad047607980db1d8d034e03484e501a6044e02080991eed034e07990e30229032e05884e501e60ab205dc09716a5026604c811301a6047405d951501024f2c2b580dd1d722aac0e880ca823b08fc249411389ca045407980d3a62a02ec04c80410d9216147998ff8819715c426394c681770b1404cc099047e15ac05884e5055a014406980bb01ba03bc8ed80cb023a379c089867d2435047698d81828177034c04c823f09ca02c41568051008215ac04080bb1e7e34bc33e818309c616a408940d38132020406980dd01de05a408e8ec11a96379a0b4c56b047e139405882ad01de2aac0e893cb177a085440a8839023a4044a1a823f09ca02c4156827d01023d3c1328df6823b139411f80b102d20ab2069c0410b0a034c1398099047e1394058824d0559034e0208099047e139405882ad27960acc7f84099a62a139408a8099040a03b4020856b01022aac95a80db1c563cfc7fb811d1df102662728115012e01042c280d301e602640e28273040a010406d8cb916a507160768041038a38ac08e8ff6838b08140768097008201a408884c723c22054104811d05063f2204cc04101e6020404c81c501b63ada0e2c04101023cfc7f882230061034e2728115038a034a139c4771df10716079841b01da025c02081c508360814076820905563f42104cc4916a5071671582ab1f9d0466088811881a7139408a8081008203cc10280971e7e33945a9409981e63ce2020d3150ae20264379858b11ba4134472887d11be227443490ff0082034c0e2808304e6026437984e5008204540e28bc1068a02041044273a796014437984e5022a0d140408bbd06061274a0881d704e50716069857101321bcc2c588dd209a)) (q (ReplayFast.packedGroup 6 0x10418382eb0486012c0a880810cfa0aa41368cf3016d02060a882430082560c09c40418082004c27280728083004c0408041061d01d6179819f00ea0da40f64081810214a40094027804e1a52040c151002613940c282930102361479c8d7503e50206132824301020542149c2650cc20542132c293030a054400982cf01c2330475d8cbf004207941328efc859f0614149815109ca0454155c1df1ea10a4e0c282430d92054400985710b0a139427f803f0276055c6c28eb7197207ce01081e503be0aac7f841858486004c0a8857109ca0bcc0f980c500d22e9c14984fd030a3ce401d925d04260b3c0cf836927a632c2162c19f058a01d2167c21b022906160c281f2858b081c255826a852705445d3857105663ce401d84f1016507ce12181510b0a139414984ff03e6362c79c80e10076045405982b7a352237c9ba949083e7004c2728073048615c40a880b72352237c9ee84e503e50a4e12181510ae2161415982931e724dd4a35429382a2004c179829285671bcc5bf42ad81f20452155c26502290a4e68a85d725750a0603492d884e7078c1394243a1ce090a139c1df1e91090e121827320390996206807585e6012c297819f22ba4f8403a84b307260fea121c01305e6090c37884ff203e0542121cd3b02a108de27f835102a106169338151802655b40208ea702a24c7c0c242198f4e18320c2c281046e010410c8ea70d920544009827d0082161427f813b035618e40c2939e843301040a8823f1d62027c13242098ad21fb20c2c8df11ba238445a88bf0ffe06120adc5f9048502a630e861902b501ce02582f3033e14bc054807301a714bc0cf80d3175d054600982ab05da0d1410480411d62325c64984e5022a09f4ab680f91d4e0a4c6e9803901ce395c0a886f11b6a1e6435e90830ca2101c3448617118a201440e952527d2086482a42ab8412139408a80411d620f2474b80130ae21614ab68ea709fe04ec1d38e5711ba01a445f84eb0ba60aac4f9846f1ba50aae2d485c527e63982149c58509ca0d82140d56d002509ce04b82658026088e33b84528413004c0f5c6770d92025c22941ab9ba605c60718e5682b732dc9a34129a1ce3a3a068c5690b8a30a41e940239ede3ce467e8e248027010400980d11d15004e0d584e501a20ab411f8209004600dc03185030ae2131c11184d70026413445f814902e241549a394771642088410f8767056e23843ff808d12060b4c1dc40138a0600dc11184d728fe1d3403184c70ff62374a92808d16420b4c1408d5d0026056c09485990811008e068804108b60824011870709ca034415681ab006e018c2818023008215c426095651b6a2f643cc81eb02e209943fd8ea50116170440841eb80c6140c020857128ae16240bb88dd209a22fc0f5827284cb06ac01b80630a0615c40b887fb011605dc13285c10c4909960d58503006e018c2b881710ff60234165808b02ee008c27280d1055a13040208c8519023a641398817118609941c3838b035a3972139d34723c2084caa48e6884cb0b240b8891b28ee4f1c34485d30baa188420385ef268e194434385a9102a1b4c31e86bb0d1a244448788d71276256c3a942458c060b1a104c20901a208de0208e568413008c06884e501ce0ab20d5c0d1048a139406882090559034606881ab2572034427f881e8357139408a80d109fe008c073806482cf140c40f40d182ce08dc01180d104ca06aa11bc02301a2059c15981ab8ae206ac281939c835738641a2844d00d24b3496c88151e5e20e467e8f6703aa52a4965416781a206ac11b84e5022a008c1a28b9502ce439c9a093171bda24cc6fd42378356008c068823684cb00cc0318b4e846f0d145ca823682cf140c0b34237846e099471081678066059a132c5031c4108de04180e3059d082607c8022835703447ef419384ae05dc9f04145aa324042068c03d016a201c82680d109ca0454966819325c200f405a91a911be03442728115004606ac0a2939e8357038c1f5419381a2008c0c9803d016a46a446f84e5022a4e7c28185250b8200f405a947b0ca24d0487391a911be139408a94910de200f405a880b104a139408a8df9080617d471a817710a60034a8c419381a2139408a8193007a4bb405a4193807a02d48d488df01a2139408a8023273e0d14281839b09fa00f405a91a911be203c3f58041292218e4378813904e24f241fe8193080638ba0c9c41b03c60c8c8dc8b171c02309c6f882df207d04e60718f0a81a3008c2cd80d0823b0e2c0f2800281a3008c08e80d1007a1902068c4fd01a20d141cb826481a3140c27e8dc9101e201c405885711424134412934701f2084c6868df118a208fc01e87071b6a55943cc8e2f223a0e2c0f282c9086a0a14006826f01a204d208ec0230b3604e408e416780c615c4a3d85c10a4a19e43348189237a452c0e88b10823b008c07c811d27d6059c03186f1007a0d142608db5224e2f643d38f0b28f617042928669005618d42fa41678de200f46f085c126824c5c2928dc91baa375c405802102222094ab285f51bbe05dca7d411d8a06008c08e813981ce008a08ec4fd068a0e5c07c8de11866158ca3d85c10cd2082414d4023823a008c09c84e5055a01047408167008a31f46c284ff03261bc45a981d1040207bc1038e591cca3fc41c5811108a6) (q (ReplayFast.packedGroup 6 0x3fa491c8f5a8267146410280ab0e4a1a4489e86ab0ca200b426d81ad0b524e9c8ef85f505c213dc099801505710166ab2900f040a15ac2bd805925a635846b28fe1053618f46af8d6300ba00e42bd81ed116622f482688bf100a286482a922d27d2088410f832d0d1a0b541dc41ed89aa16a48d981ec80b3017401c9565098a14047f0805903f9032eab2900f08a208142b5840d047e09a462e8c591c3a0a6c32d87350c7a1c9406584e50a321a4489e86ab059200b40d68df507160f2428488c71192243c47f868b0c763042065ce1d18ae316c2bd84c51c7e01a420384fd10da22ec4598857209a22fc06480c72866185c196832f043e18a42ea868d278a244448c86bb0195101e70e865b2aca403c0d0913d0c460b2417d8df507a20e2c2f08287080e17aa228c3ed1d5d113e304891b00165222206c40d089b0bcc025838500e510360768eaf007e02d440588b7081a3fa2224d2711e0905d62fa81750be507f60558e3f1ea64b4c02781fd09fa065c91a85f30b7600a40d0929e888f074c9f144458fbe12143ea41438be617d40ac859d028505d62ce81748883004c75044158a1e105221dc5c10ac6086421d443d8fba496c248826a84d34c548738269021510562b18414887706242e643c586422faa134c2690a4a158c2e0947b0bea06242f5866904c624d439c829a84d314342b192330b8208645ce84f50bea06248ee8269078a496a208c17f1a250d065b3862717ed050e3248174813b1604598845f0bca19141a0815880a7014c04e8142869f07bc97d41a1878206841a7408b88221a4c04543ed8af60bfa1ecc77527e2264c1f6800287130f64610402980520e221ecc6ef0eea4fc460f83d9213a304a21cc5d10b7e0d7a14fc29f0b5254020c7c519031e177c2f9443380960bcc1c244318cb6416a213c3e10a920d32211c38d2a310e4e28e86b2828702ac2b385810a1e4c6481c807b09ee1a4459881430bca19e41a0c3410faa1e341c982c6869b14645a08b9f293a176c34986910f521f7c25684b506991056a3d85c1246619a433c8219031213d439d44118bb6117c34888730f524a42206cbb32691102632d827d05920fe414385f5080f215c2d488bb26910d8619e8bb686ab00dc042433f862254a43e192b710524f2c107835506c255f2118c0390a0a48ba0d4c1f90c0a15a40d491250212420411880d5067d10164398db087f7083c18c81a9021106160558569030a1f0c10783190a96348c1ae86e684df05fc5f0414d80263fca042c38b0bf6053420081db22f620fc042883a82bf0e2c0f28dc910162094403904b209a203c42b8045022204d409e815f09a60a1c429826f213d0fae364809707bf081c1ef4299853244fa1b7cb191786108c5e7434b8a320dbc1a540a7814e3fd2191c32320f202bc16343658a7a337a123c50506c9061e1238186871300641c442198c0608621f4c6f9158d050e3b7814287cf171431743df8a322c4a1edc569234d0f5e3b4871e876f15f41db418787be061a1e4c045280d0e3e35e838e875f143c26e416187be05821d4c3e92a190e9e0ba85ee8743098c0ac439b8096463484c8106872f04547de407980f24c421c9c76b0f1e1cec2d1859f0be10e262d2817582ea17821c2c0770a3642621bec16715ba3b7a1bdc1671db6085c765434d80ee0dbc28d834ba5b64d141eb434986922cdc585834716450d261a6834b06922c021a6cafb069a2c7a1b7c76f0fc50ce603d833908bd0dae1aa841906c30d541de847f213a11a21aac46708ca0fbc84e4351817e2bfa1a1d39f281a512219dc3011c010ce62f184fa86471e54209408590ae2094042430f84e20cac92843038ca2444a177c59b022904c66b78131050d0b3e167889085af02fc5b142cf9092211c41c904d22350ad60eb86392246211c96442ad8aea086c31c863285570e2c0f08b268553413419593f8852f086c6074293807a328c14585a9233109b67828ff3200e0c047c042658f8613ca121c021171e3ae211bc1ef255d080e32884d8836706cc43141ed86023da20c2c31922f905a601b805882cf086c68441518ad21b941c2860c8293439c7fa41398b524eea09bd0e1289101661688949154e016440b41278b5616b446b408ba31623a202cc1270111010609b8948802f08040cb80590ac6173c6f780172982477c00e86848027004cab6818502a2010409c81690066018c281801304fa15c42638807101646a445f87ff11be4f1ca3b9139011616241f482b505ae216c487868d0d724eca09cc151008204e489f81510066018c281801304fa15c42638807101646a482688bf02921ffc46f905506fa44e42c58349188504e609c804109ca06140f68f090406059c0738114840711cc78441ed830a01042818571100e22fc0a891a911be162c378947700c6202c3ff913905921a240f641f38d8a432a0c2c041227e054209cc151163601060208e3d02a219840a884ff008215c411b813902fa392209cc03f0b0a061409c41eda48e004a0c2c157040504e609d8de680830104040c52f26590106009804101020bacab5408180821394156815102720a040404139810204e40a882430082560c7a192ed228104e6009852900821394156815104860104ac182ab027102060098529010104e609c801300820c1c0a882eb016e0a5c40341398026) (ReplayFast.packedGroup 6 0x3eec37985730c72524446f91a904523a9a11ece791a723eb2114c6f3228227647e941ed9d424504803417b82f603b40b986f3005a09a40f68221046a0dec5cc833d16dd088630283e083db05cc0bd80ed0de600b413481ed046a0dec18e8b6683fb045480381d71f0107b60bd8047081505ee0b9802d04d2041cab28083064a07b475386f302f507b637981ef04422d9c0c3c26104ba10f20bdcbeb02f63bf47bc893307a63d0a0bdc6f3002615cc0bd82b316320964133826316ce2f5c56f849b277e20cc465850682f70f4c66a417384d200b480d4119a8b6201c8a6402d823200b40a5c13b1e2d00b60a58173005a0464724850500ba438c7e3417382e608142b580ab005a04640a580131b6615cc0f6902302f600e4282897f28fe135c2d4865123664e9c8ef920f0c22180462381870f660b248c2835e83db00b408c814b02e615cc72480390a0a25fca3f85a92366550c0c3d425043a3e4a0bdc2050ad631940d8417397fe052e08c826902960e62096c077033e4574096414b823236cc016813b029611340bd93cb202215ac17981af0a5e258414d8ca902e505ee0a5844d0b4105be0bb8639052d052e134802d023236cc0b7813b02961684051842703f240440b9c16702e605ec15a8f9282e702fc0c3414b84d200b408c8db302de004c08a86390b42052c04ac52f012a11aa0a5c21b041e07e4808814b1f1505be09680ed00263aac01f80b5100e067cab280d327de40440b9816f28b64f4c7c5412d8a3a067c5d7818f0f5e170c89e82e7231644c4222860b08790466016812d045208f408c8d110de615cc26281ed007214142c5917727b2237a0f6c56b040a004c09d8c311866378c0d8c51903f904661148d11025a09a409d802d045208f400981b1040a1bcc2b595650486146408c831d03da2f6c124850522e252546ef907906dd06c66f181b11dd508f6096802d04523444102823d0ad64b7c2b9813b04fa1bcc1588519067a032c167829b06fe0e0482e8bfd18022c8c4558c0a859f0f3c3d783ad224d0ac637984c50d7a48342d482b10573004c721423d84523444134802d025a08a409d82050ad61bccab282430572063c28c81ed023209248b89495047a0c7483c8bdb16ce0dbc282821d1bfd092628c86b3223a25843488c388233559412182050ad630ac12487b30f4e0e9418e811906de544215cc20500261bcc15c8cf709fa141422b83a51c3638c46f98b291c050ae610280130ad61bcc9dd85a90492386c158c97f28fd092632d82e08487363c1e94229845200b409680ed013e1bcc09d8243049218e4179856b035e14bc4b0826b05350926076809f0ae613149e580ed1db232b42b581af19520a6c7b281d1298d090e114802d025a1bcc09d82430c72524400988df21fe22d40408389184224ec3b18249014609ae05f8bea84933bac6618ebd196a4d242d685ab0d761ae43fa424381da3b8a114c13b005a08a4096424182ce031a114c24104ee03b404f856b0de6045428d82f3035e258465482290535061e02380ed1af6061a120c0ed008e15ac37982410c72086c5b882350c0a07e46bd91330639090607686f3022a028c0fc8229817e061e11a816716cd04b62d0956517fe04b4016813b04d211340c3421f8096050a0c3c3250de6061c7268e510cb62fbc5d780810eb60ac47254187807e02d4407887d0ae6055c27e86f3064a2fac041819f15be061c1e982431632096413382df16ce2f5c5e18627048210745fb903b179d061e0cf87af0de60c945df81ef0c0a047c67e818704522c641308bd705720b54773412d97fe1134096418783de4f4c1358cdb06d104b6016813b04d22ffc172812d040e1eec25d87db063e40f4232412d864a1bcc0cf8adf043e2d9c887825904c2188c58c8bd7073a0b545e1812d030e396c32b874b1dd9087e0cf8adf17d6020c109821f0c4e34345fb903b179e09241338bd70482108420e82ce8493067c56f8beb1632433425f839d17e609245e142e5aaca0b92196c03f06690b960f78605023e2efc379832504422d9c1148261064a1bcc5eb8b19224e0ae43798cfd1fae0b562168429059f2fd4a9b8bc285731bcc192865b17de4ff4343864523163702110c21319d62fac313925717ed06fe19581bf201d00b6016902480b31e9c08c8cea805b00b4688802d04d201620d7c52f05e619ac35a405980b208820a5c57b0bf6075c167414385e62baa050c65b15aa4d2202cc0a10b424f2c807852f05e6437c4b0866b1952016208ccaf30295028609d80810a5e168405081af084e403c05181f905be08d41be8fe9017e4a945ab40a3835e109c15c40a1808e02ac297808108ae44f404a81d103f2028416a865b1fc23cc408c8f68814346bc343872d0e6e19240a180a10322026a04ac56b008e02ac29780a3012a1ebc9f7817506ae00a414d8b970c9a1aaa170c56b0c0a46cc30985a90f320b5e490934885ab07e411a837d05ad0ae6023856b05c900b6016822182763c5202cc3011f2100b622882050ad61034ab2900f005a391c02c85191b7636dc0fec29b019719ac94a4059807240842808951065606fc40a8d6d1f2100b6228840d04d2032c01c80590a3207b40c79565040a15ac6dd802d053507b61dd83c70e520bec89e402d8a32403c3928691026644f435588bb059219440168857035a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ebc2d48af71fd2196c81240d38ca2328a066c6f9008102160a1808481972f4c025819f0286004c77a40078cb6001a053c57524b9028602280a08147004c756409598560082045cf0b1ea224cc7c34041803a15a43db87df088a1f543e5878f21f900ae2228ad0803b0014802801d262a00147fc802b0276042409d8005003a00ac02090031f5606cc799808b0c7215cc272821b084e3fc404a823516e63d047bb81e102224f8c99388f9108205e40c0847d0bb10256213856b0a3607e405182cf0361022e28d932c8083022c020808b022a18e42b980131af23fcc77a821b1aae389c04a80a7019606bc2fd8ca91ee102569e5820f0129032e7f984c51af23fc405381af195233747b840a79fe2020479d852f08ae3fcc7e5913d07161022045cff5027604247fa813b1dee3fec7d3821b268e20540348577098a35fc02386bd2426388c2fb8f7307c232a46bd81af0639010609d814c8057007498a8041000a00747fc808b005606cc0538e2d019a146406582051b0e15ac14d40cd9fa2196c58682c90ad6081412440a78a0a38b2045c02b00e3004c7ff404181da0072015d3152aca3fd409d8ef701da38a46bf81b3005615ac102829b0e4a01040d88ff51f9a365458682c90a3244f2020cd7f036615ac102829b0e4a3fc47148ff5007213f4417818f036244f479e8fcd02660b246ca838b161100ae714857b1fea13146bf81b31ff6029c2b58205053600ac82688bf268e08cc857402b8e6a3fec01c80ab0ff622cc69b886d09aa05dc7e685a900a209e41d3401d800a06cc00e8041005639d40388dc701163a3c00984151d21022e09d850500db01b472740718b4204a2015c04102160014015801d008206cc083813b019a034c026851b1662177c22f887300e2022a069c13b0ae63e8c31c8c450b1a237c8d481bd223e3ce2066c01321ce3fca042c0131d21007601580051d2601047d380851c521eec0668ff50ac6007479e911f100e412c983906b1ee500762b190f11afe06cc8fd85cf041a185415e801d0c024772066cfa702763bdc02e92c0810b16840a44041aaca00aa016c53d0a922cf2015c005005a0104015810b1fe2439c7478fa3056e4502015c08500823fe40d9802b0ac617042868b9d03120864082845f0c8a0e8414d402b8ac6004c6bc85c128f655b429282190bea19e43348263005502168738084816f1db427c40858082004c7f981b3025901067fa804121ce042a020c0411ff601660d9841480833a4c7f884c70aee4c5ca268f72805b1684002802d1d2e04ec0d98bff002613447f88041025a3bd408c8f70808313440f78605023e04b4069402d800a400a003c1b525710016134802d203a00b413480b7000a05cc00386f30ae63eec31c949111be0f842fb8a972425001e002800704d200b40b980b70212259c02086f300b218e4042826b00261bcc31c822f0ad6004c5a381b103f90216379810c80b3004c11786f30ae6383c7d68f650bf601640e8853b017e282202cc6f30ad601640d8811480b33d947d6831d1f2e54a45048b19006e0214674404182e6001405b8007005a09a40848041002608bc379856b019a18e4a4888e7109a0c4c02c90071e961274137410d863a2faa066c109002608bc08a80598c0a15ac0558581058e32a48d9864b0671010600986f30ad6383c7178e370c72524447288e710fa21348ca83272392084c8b381e1062637c2002c0b701b65594020800504d2001c0168013016e08142b5805904da03345cc833d021a330465f81b0821b1bcc02e83f31fda021c571825d16de08747c340cd9bc20cec71740598de60c741144041816e15ac3028b3d016e08142b58c2b030e0162002c0b7000e00b413480db1e0e0014ab281bf1f0500169ba856b0c0a2cf480793bb0b5230ac71c8f0700ba15ec102805926721af4195894b20ca01046c78213021a033440a841d083e3d340028390816f001c085956504d200b4753817b04d200b40b986f30ae60c841e28a09033202dc58c880704b206da0ccccd5004217140cb8be315be16c4475893d06ce2fca0bdc17b02e618140f78871044e1bcc190914306820f120bdc105000f001c06c8173000e03b4379802d04d2099c19e8b991811001e0bd81730ae600b41348013033207b413393dd11ba23440838007047a3a8473482971cf108f62b993dd11be46a405b91631109001e1338ea7034e15cc9ee88df10d243fc8d4841b0de6228c0028007123a42240ad838f27921d1c3cf8329129a53da117c8731b2d07b6ab2819982f605cc3798573005a09a41218261033207b49ee88df11ce46a4426822f1d3239a44488e78845f02dc11e81d51a723de20f6c5730c723eb47b2823d0bf60c84504853a833301c4056809f0026012c2b9860504ce4f7446f88e511ce46a443e884d03da21cc15881f5228a046c4ae822f03321f12158c01303da160437982b11d3239e472e919503c2308a158c8771e4e45047a142678c723eea130c243020d07b60f68114848709a4016817301c21bcc190822997320d820bdc17b01b205ec0b9802d04d21bcc2b9801301c208a413082430c72524446f88dd235223441338ea11cd20a5e2c08d030ba62e7a133c6f313b24f5c7b3426181c208a4379857303f60c7c50482430c72524446f8ea71146480467d4243813e04542c0834c8453) (ReplayFast.packedGroup 6 0x7ca008c01101ba004400785850366017c04e808b00261c040478c8b048e1944ab8409d81160bba047c50519e9022e37e88730ad202b428c809d2ae101860f18f4480bf0044007850500be004c04580612ab63aaa045c00f0022017c123850500724e7c46f88b509aa16a447087ff0ca21c1c1d94061ab26028a02fc05f01ce3f1a02fd59301ce39fa008c00f0b0a06cc0af801100be01841888b03048d018607983110ad632b437e83630b6e490a02fc01102be003c282805f061a0c240b9405f801e057c008808b0ad600e428284c52a5204bc02893cb155635ec0e8814502fe15cc123939f0c72352c46f88e111ce3b446528ca1116a056c3ff884d0ca613549d5808f04ae0944093806100be0f8c23887f2828b141475c83431d6504bea94808b002615ac01c8505025e05fc123939f1a96237c4708091116a1ffc26a93ab011e16a43a6800900c20b240a282a5041e00640a48f0f1dde3b44302951f039a14642218b2e8293196c1718ec4828b052432d814482933f5c7628eeb284607840fc8519167504be76081491d69022e0798ee28023057c007850500ba0044871831101160dd4097408b81e60c4411a81150a0a14640b38b5a80230174007850521c6057c007808b061203cc7e381791e5a15ac01c850500223e7c30281f90cb643b20bcc115022e17140b394eb1025022e0af856b2a5203cc796808b00a22aac6bd82748117003c0af952901e63cb402e85750a0a13140bc817b1f3a09ec045858a82f7083c079850520de3e7a0bcc15f01e654a40078179025e3d9400881111ec623c2097c56b0c0a07e449c8d7a802315d401c85051eca059c40991f7102a22d426a886d025e00420bcc5051e563c941c18f2282e7072c78b415f801e14140328e57001e057c02e850521c639fa0afc0131d5a14642608d050e0e1f74ab2882f0f4e495c74f8e611ae233ac08741498cb6091a08fc271249a4ae202cc42f0515003e0078ff9001e004c02c8ffe801f047c0078e3c813b0d8c339809c823f003c02c82b8814f004c720400f814e037400740a7801e029c98a813c814f003c2c281b3182a052408f8da31e1640747a8805d01e63eec0bf86fd030a18e40539008829b1bf419f4149982a3c2c2b5857501e63eec6d1821b23ee20540a4860503f232a41f08aab022e1c948048fdf1ea218e41d282aa82933eec7c382350c7217ec4de9212823f013c1058a85203900464718f22801f16140d9811f0022004c80b8ea701ce003c7dd4133966204662ed835d08a5003e2c0807b002608bc0198c910a321a4c598800f0bbe3e1c19b83bd2b0e526a063d3551661004608f8ea700223c2c7dd857500ba086c099408b8de2100a008c11f1d4e166c7858575006640740458fdf05da004480483070d7a18c481340119b46004c80b805d0aea046489f8f87101e201c0ca81ef0fd641347a880c703ca084c35e8ce107fa495c9e480110ff218743158b4a81174074785805d0aea052489f880f100e022c3f5904d03de031c109819d19c1052602e827d1a1a084c099d273018d047e2c281b3023e016407393410a4a1704383843b0bd617d42ee81a5077e0bd47be412980263aaa08fc0590146004c788805d0026047c08a92d921c613f48908f56823f004c2c281b3262e3e348fa9049102a3d5c8d480171b923f9202cc58500b1043e12f8e70821b1704919850d173a13d408640b78ede02da086c66d0cfe17042b281891c2e4c72066c1671431032e2e78c28814f078454840858b0a1bc400e407588261e4c1914073976202fc58f4041a1ce001a016d1f921c9001e02086f9000e2f4c0398ff8800f010437c8073000e3fd40cf807500263fcc03b80ed22ba00b203ac52f033e01cc0038ff51de6020c7f880131fe601dc076915d1d1e0c947e485f502323dbc01180810b8607bc2e3400781da0334087808500e6004c0038e91086600b2003c10f010a004c297819f0f5e010403981ff007e001c8ae9163058a10cc03a805b1e76084c01080a70195001e10380410de200b47e580071ff900b618f802c810b010437c810d021e01cc020819f17723a5408f8e810096021208fce4f0aea1bc49fb410d80e63a5c03984fd023e0c84086411f864a4ae440588b709fa067c7f8823f010617d404085a90b860e9408f8ef91f9e3cfc1c5815f03ca2c3c0f78f74823f4d247e8410f80e6400a04cd0451df501ce04c804b05e60e140398098821b0bcc0cf839b0ca2469457b4099821a02640768ea68133038402086f901320434076831f005a04a2086c0e1021a043c0768e8a821f03b40708e5700821be402086f101da071c758410d80821be4086809901da0c7c016810f1de200fc19a8fea805b1474103802d282e12ec3dd8b9f293a16745e884690d221d7c84987d8813303b408f8133023e038404c813d8026405a04ccf07202602647ed411f8082118c08f80ed00821bc409e86f90026394c74281c71d5504f608f80ed1d5d047e08680cd023d043602086f9021904ce2208ea2825b0e2c0f2813482532ebc04085c3074a40247ef808b069e3d42087c03f016a202c45b8825047e020c5d780810b8616a41d28af72692197480881291d860e2c0f2811d178a04f40878b6c825302d44038f5d03ca448ca2f81ef1f25047e009803f016a3f9440588b7175e16a49a49022821b)) (q (ReplayFast.packedGroup 6 0x1e4c391878721fa2f4480883a5178d00c600d8af900361614008800f012e007e1a2850f08be022c085401b8022006c00f8031203a004400783450b0a417a018c011203a025c00d801f062e036c95a858110e602ac64885190d222cc42ef85db04160d6417885c3034a17d200fc011001e007c1a28b991e163a9c02e92732835007e0088097203a1614008800f068a0254085401b8022003c00d801f00623f74784832b05a2017403a83f2806300447ef8011001e0b4401b8345173215b4785857500ba506c138823929722054378885110d20a24142922105fa194435b841d0dd20c64804401f9fbe3c2c753830f1b91006e0088097003640744398c910a321a4459885db0ada0b04921401b8022025c80e858110e602b4008800f068a16142b48c910a321a44598810b0bb60f7c1ae835906361ef42e195330c19004600d80310de602642ba8011003e38548149490803f0274008801b00621bcc04c801f2796071c710401f8062027406384fd0ad6004404c801b0026390c63586f31c6a071c1808e211c1208dc654801f188e192c29b40c7813233dc00d403180620044724409d813200440188e491ba60cb400d4099806200442c2801b068a04ec6f440118022026402e85750062141403a940e813300c42c28011068a34442828039002200c42c283450276026437984c50ae6055c8bb829f1cad0266018858500220d140a54075868a16143788004806300c415c807506ea161404e80750132031c0a68108818f00c403a8c6b07d501d6018809d00ea05547044075806238d403a8099060237a204cc031013a031c2c08c6b0ada02ac3648097013238240e081f7003218141049399058e103c1f840998062027406380db1c2a2abc6fc86c9012e02643788d20818f01d41a285810b0a00c4635809d0ada02ac364809701d2036c06340e9806238d403a809d1c12036c1fa8e14818f18140d482c70db61b0c36290cb1aa902762c2801b068a042c01886c9012e31ac1ef80311ba638d495c8807013a37a4a2d8c9d1c1102763648097012b3244045c51901162cc2047c7b708a61be4339866723fe46f40a8408b8bbe21cc34986f92acd00c628280110026022c0478095022a02740638aaf279600c47ab8fe5117a05fc1689472818f02740478011011602540098585201a04548b080c7002600e428282310b16194446f88e510fa520c16482d11fca014495a8317054e35ec10583871f1a3d5c2008daa818f004c6d885050d92025c37895610ca219dc15d8fe4813b023c04580a2812b028c10280131b620252047c08f00220d142c2809d021102ee3db8144813b15cc04e80390a0a081405d91770b52486205dc6f10d92025c1f2409d811e022c00886c9012e326472b897f28fe16a422e408f8a0a1b2404b808f013a00c445b88e101321bc4a474099841e0c643e186e7013223ba04ec08f10e600441a285850216081c04ac6c90175023e047809d0ae608c432886f90129027604786f10d92025c04a8127013301ec2c08873015a0d742ce80c6812b1edc2b4926d0aa60254309408f83d6022c00883450a0a3a2c1688b0d0ca20c6c182408b8a0a1b2404b8455250d006e03a9569003501d6047801b011600440078e350ad607e455584d11b1e01d47248e210ad6196c6fc80990316215c3cc88bb2a96355203ac56b03f22aac3028311224a072499c93990912104c03a87230e5e537452587128133196c574408f80220ae40088e350b0a06cc0078011003602640458e150206374c0f193c32352237c03d858110e61c1c9cf84fd1662117c2ef8693237d022e2c281b3001e004400d8099011638d470485730ad6131470a85fb19ba0274724408b811600440078e35011e374a05cc56900bd022e04c801b0022003c2c281b30572022c6e98e151c12392459a817d0ae618e440384fd11a255045984099803603cc00d8011001e03a46e9408f813200fc05c8807011e3822074c4ef0b36392204cc1dd1c11023e8918de880e316a43cc865b05ad01b6042863901d1006e71680118b0a01b4008800f1a2200442c2800f00da04ec01c85050366023c1028573003a1bc48bb858b046216a446e8651282e46cc9d3920f0c2241343d9812f237a01c434880990c9e006c90f412f997247d46874099988e0c72047c0110b0a003c036801d0de2161409d80390a0a026474b406d802201b40478585001e15cc0978108828b10dc44791ff280904be3db8585007214140d982050c2216a48bb86f107c9023e007806d011e1be42c281b3025e04541238651086d04be3db80ab0b0a06cc4398581024e170c2db92910faa0d6439787ca824f1edc90c85690c1a02fc44f4095817e1b9a047c0db00db00440078505012a049c047806d1ce9023e01c8505011e1bc404c4127a60a15cc2b487b7185604bc72c8e4f024e3992097c14903a2051204ac0110ae6004c007812f1d22025408a8639214d0256009857302b6025479d415b8ae608040a4c0390a0a1edc04786110de246ea097c0110b0a042c0088573001e3a5c0978f41012b15a43db8095028b14140479461278504be2c28573001e00e428281b30402160443980ad0ad21edc72292e70aa60ce42d4843922ee1914378926c824f00e428291f50222087440a88ed2726204a04ec31100bf1c043db83ff0dd6227c8ff860d0c8e) (q (ReplayFast.packedGroup 6 0x504782400b800215d417f8001018a02c400785850016018602081068017002c007806100ee068c0078061001601dc00080b1018a161403684ef02fa13f496e8177007e01c405a880d1096086c31c82512ad209ca038c00f00ee02c4062858509de05f427e92dd0aea00fc17586bd016a409c4078327222e01fc1bc87070f3619443698799088901b6007800b05d6018400080f901d208fc0078077018a02c402985850a36399c96e816f1ea1002e000800b011600fc036807081171614007800b008200040298fa31f920adc6e440858de201e600782f700a601e202cc00f05ee00040be84fd00a6161c776870706f21e6402c400b801e000400582f702fa13f4029870700f30de421f8059a35e00aa005c00f00c201dc00080130aea014c04182f70a3a01e402c8dc9100e46a482688df0c721624283877d04364afc1bc88cf1ea2002c033865110ca303c821818105b901e602980c71f750186000801300a6003c2c2806100823e947f9803f00d90186042800f03860004175808b02fa13bc27e81152572201c8d4904d11be0184183821b258252449fc805b0de20c9c8ae8961261e12a403c4061802613bc08a92b9001e2034425821b0c724b0402d81a322ba05dc1288c0f00c10216000808b010a004c7f2408b8026014c80b4085a572196c40787eb10ae445c01f800f01061af4369811f0662022a000c09d0002028c0428585001e010404880472796040c064814301b205dc7718f030c72524424e83f511ce3b4c426811704ae078476140c98206024404e800f0b0a03245e9810d80263c42081c09d01460244091800e813b040c00080a3010a024413b93cb0b0a003c0208fb306020cac04e8f65123654f4082c56b22dd040e08180130002028c042800f0122011c9e58ff10c72086c82894910016237c4738869109a04140a1817704aa0434128410581463ffa081c0a300e3161400780411f55000600080a3010a003c048858500e2040c5e9949111be43fc2188ef08207014c0b6800e817b014c007858507562f4c77240718b0a003c02080d91dc501660298fde800315d406280a3010a000410d949111be237487f904d27f2016481484311fa101660298b988003003c2c280a30082045428e8077016e02442b58001041e027c05e4001801e01642728091014602140818575018a1614020808300e218e410d90510b1a002c00088df11ba239c87f8851116a4134468884d27f20414093865b196a0a2c14493490a720d1c156816104a9049e7eb92c9258e3dac08b8f34820b3f447f8865b05161b54217842b04a501c6048856b001e028c04281030aea16140208fb31f3e196c0408f2d020a18140fc91b300e2184a082cf6503b6044489190ef109e20f44d888190016090202cc585001e028c0208115043602142ba86390b1a239c42688df10a243fc82880010016004c0818fe5201a3ffc32d916700b21b52081c575020618e42c680c500a6086c46e904d17324fe2081c585001e0104074c0531f7502f605e8691293a15241f040a3801e03bc048c585001e024402085a101d102460748103020a02440b8800e812355a410d800f009618e417b852f0146050c7338e9f1cc205dc02181e106f2094454886511092002c00486bd21fe024443493c9026a1094369410d883e4f22082d569001e020c0d5800f05ee014c0748345020614bc98081c31d16196c08286f108d60de46e091af0d261a4421f844526220562082ce8b001e4144a48800b00b6237c3be88511d3e26c47304103818e39fa074c0531d4d03262c2800f068a010408a86390026014c06c8448818f03e400740a780b634d204ed04d10ce4daca0d40998b86549a04ac00f00a6161407c8006811709c488993c905160f747bd8bcc80a7439c0074031892a12bc25e8192803f02fc389401191ba086c154400f8022003c71e800f18d2004c20a8e4280370cac227905a801f003c01880a3001e007c0188c950829003e02993150116025402e808b0ae64c54008800f00361bcc1a28b990192205440d90ff10fa4f2c1a9900920ca1084844405381164c5404c805d00a502660459315012b0044785408ba62a0044009901700224c5428c8b3101b63eec2e980110ae6006c00786f30c72524446f88dd21fe2344681856b1f0e181416640538022003c00d86f31e163f7c2ba8d8c806302c401980b5003e203c88b801b00220b6c007401f802204f4008800f0b0a0d1408280111d4e0044007801b0066007c2b982671145007e00d8011001e44fc3798573054613f422f8693105e3d444a791c9068a007c9778cea803f0c9c7c385fb16b1006e00d8031003e029a018c0110026006c00f9015262a00c400f80110026006cab690148063007c008800f0026006c7558fe305a24054181947a803f0044009801b25c2405a00dc011003600c471d8c15002200c400d8e3b1ba2563c008800f003e00c400d8de71c76387c6e488072352412c46f80752922384c8f293171bee4a6c7034031812e006c0868030803f006c724801f15f2006c018401f8036025c72480310b0a004400f800e8063004471e401b803630540188011001e0d142c281048063006c018850f2072117c34b80528063004400783450b0a042c018858110e602b400d80970022003c1a2850f08be1a442b1912123860ebc163831f0d8e) (ReplayFast.packedGroup 6 0x242098c4ef0cb653b405e82d10261025e0b88097026a50b447e809f23b6004a04bc17100820dd413280212786412404b41a38abe3f5437d8677249d05c60b881a3262e06c407f8ff8836305c42ae81a3277616a40f78605008203fc0d88501104207948998ff08363145407f8ffe834705c4020904916d105c69448040817700ec8f98c2d102a46a445a93092785010602080fb0362010405d8e3503ca03fc0d192671c5902ee1f481b0808301040d8817125c202ea020c0f9008106c60d88171013a06d6873809e836303fc0d8817101f638f428f803b1c5a02d440787eb238605cc71041b181f639220cfc0f9031d05c60cf81b101f203ec0b841b1833e02740d5c0ff1c59067e1a2819d01f6067c0d4d2b103474234721419f868a067407d83ed1c910676020809c8333038c04e41958426044e13891f90fc2044c9e44193a1ce04020c8d4e5026906368e2818d15e1063e07d8040831701b4042857b043a06120bdc5010af200e48fb9359284a205c32882c9118605ec35741878bf6061635e832b242e21bc40a90588303157487d415982b204d20bdc689054104ae138865b0086131442888b505060a2c095934882f3413c9b3417384e24cf20afc6bd0656057a0b8c04100d905be1c582f882db09c49b994f3267902be0578605058d059e2b782fe82c315749d7415f8af617ec1488e2282b704f40098135237202420acc05b237202120abc041017500163788004829b077461a4149983a0522065caaf1b1d00a62b180ca804b0094014414b8df20f920a4c56b076d04b6109914502cd047647e880f1016215c412811d15ea0e3401e400391fa4acc001403d807a04b2039cae115b6108456c4059883608fc10a81d700b22d7403941458a4219d457e40018002461a0a1c0011ec105060008c58827b000481241358002403a099c001191904be0008eae825300047e24127800233c2091c0011b6d047e0008dce8233000473d4115800239b2086c0011b75040e0008d4081d3000437b40e180023f0a064c0011eb1031e0008508817b000480140bb800238e205bc0011eb5029e0008e5e81470004794409f8002406a04ec0011c8d025e0008f82812b000478e409180023e42045c0011ed102160008e0480ff0004810407980023d4a03bc0011d5101d60008da680e30004708406d800238a202dc0011c39014e0008f9a80630004798402380023a1a009c0011fd100460008ea2801f0004647400b80023c52003cde50003001c000800b002600c2000c0010026001c20280ad0d92025c029800f0022405a003c00b000e014c0118f0a8017003c00086c9012e002c0568013080a14bc02d85810265016e0058013001e0364756400b800e395c009800b1e2100c620280308047336401840118b0204645cf4007818a001c11f80230022161402d405998e22d52008c0c50026004402c800b018a001c0118585047e041a02cc58500021bc436480971d5a36c42c180ab01760164229405f8ad2017a011c00100221bc4011405f8f6e226402f40598b6e0d72008c059000e08fc06285850022016e05881068023016c008800680b701640098fff00163a5a02cc0010dfa0004011c7b71132000436480970171001e0078095022a01dc00380230a3a02dc018c0010d92025c11d4023812a03a2005c00f000215b403b851d016e1b2404b845308ba16dc93f80bf2485001e04a80070016003c023800117f63eac0f38fb28017025473f4007812a003c0778e7e8003001c00785850002014c1cc40078016001c03a800700230044a48400b800e16140078345008200047e340078002401400780230096002c2c2800717a6000404b82eb00b200fc0328c1909fa016c6688f0f0286399c0bb85731d8218e4855911f03be3b44406952110961bc401881af0c0e2f64a5887de80b7003c01182eb000201b402d8e671eb9016e0368575001e16140038bd300b2019427e8c19001600fc01182eb00023d540cd81a306d2016c11f8cfd25a208b47c5821524b901b600580590046003c31c821b25b2029c6074059801e00040778eb08047002c11f8585000e016405885a100b2003c003858517a6019427e802280b30004802805901de003a02cc00f000204a428d80238e0e01e2005c00100163f1a001c38b007e000c09a84d3001a214a005c00f01f20004007858500823ea2002c3450009001e029901d00030004011806d000e1bcca5f4007800201b40118007013e00fc007858517a6002c058805900960bcc08680770a3a02dc0a1810702ee05f40c8949b0de2161c1c990ab0d261a441bc8ed311d241d433d86072b110166007858500462f4c005807109fa01fc77d800f0b0a008c5e98573000201b401f800b05ee399c7788ec30cb601640ef80852a4101fe0098023001e16145e9800b1e2101c60008023001605f448580bc80db003c0008023000e16145e9800b1dc5001e029800f0b0a13bc0034023800202c4029800f0b0a008c1a2804100da01c4125807f1ea101c6036800100461bcc03f953100e101fe2b981c480e301b4000800b00a6003c2c28dc927ae0a74797406d80a616140078023068a01047dd402380160004029800f01061614036851b00e2038c0708c45166215cc7d194910ba618e446f88dd2352234488f8d03004501c60298f0a80db002c0098053001e)))) (q (q (ReplayFast.packedGroup 6 0x82c59f40d180820b4401b80670096332480e850128e203d47e340bb809603dc033c02f1d62012c03380ff009602ec0338703018a2bb402f40cb87aa0f0c0d287ae8177012c295804b00ce1c0c07f8faf0a92152c95b80bb0b8a084472240bb8096019c38181b91f5d019e025855f00ce02ec10387c30c26152404940bb8096019c07d804104fa031406880bb005e3a7c6e9810f1cc102ee033804b0abe3182035c02f1d2d019e0178e971cfe019c74f849d008209f410d80c5067a0c6c1958b5523362ec2033c04b008200bc0628e7f0326019c8758ea71cc239c4022908d1d5a09c4915404b80b2010409e806b0ada09f402581350f862abc18c83750c26180c1b595328097012c030827d018a02f40ce80cb00ba00dc1688271016e0e2c142884f209a219c551404b809601ac69f810316a5012e03592c5018a018411f83fb009604d2035c06b041e04d40fc80610097012c048406b840a04a2030c311068a06cc05c4041808201ac09e824d00b300bc097404b818a0cf405e849d06560162020c06b00820184025804101ee158405d8fe71ff902ee07c80bb202103e69e5804081770c047c980410096408c04dc1490afa144c5a0404b808203c40258e48811b09e40ba404b8e0a468c02080f701ea4f2c808852b0096206442580391fee3ee410d849d011a3d3c0c19436811b082ca1f4039902e230c03485790a0213b485786890ba600e2025d2e91f8d00e601c8815102e22d43ff92bd011a05dc07c4041808200bc75840278e0a434c295804b05e602040d780bb1efa009c1e883cb06d2026c92d8161075901063db804080d701ac00940cb8196112a035c06b005e3a2a035c06b1fd5041e1058705287d01ae9408fdf01ea03c47cf8e2100d642347f2406ba5d2205c46187ff01d234dc8578f3502ee01aa07cc5ed059216a410186ae81d3010c2808370818f05ec7ab4061862e018205dc7051b8101f61e083cd00fa0d2a04bc0ff0ab60ba438580c680c314ac0d140499136147c84686ff031e19d446d81450d5616e415f81a105f5010629586fb0cee0d947ea402f805e018402080b700920e5403081b500c2012404b80f90251025e01f806100fe010405b92cb19fa0242030c0fd0093018401f809700924a640208f40809302ec04b8049008242347ab40bb8176025e0c780b1018a041c0c7804900c203a437d80972562044c403904d268e086c7d54113a8f24f0a074d08d009102ee02080b6812f044c7e040498106012407d819c8093025c030804901763eac7cf819b007e087c07440bb80c202ec089d2b9100e413414a936706563ffa05dc061012e02c473380bb0b41012604b80610092196c802813d2562408c73380bba93e1a7c4864049812e066c02480610176044c95c8af72086203c40385a90b4e215c143838702a6046c7808090822702ec030803f1f5605b47e340bb859202ea074d2991f8102ee04b819b0092018495c8af7101e202c2d48857116e349427e8369029e07441388292812f01047a0804102ce3d72032c52d26590186062806501620182032c0fb005e019404b804121ce3d4204bc0b1018a2c7480e85c5012d01962bd802f05fe019458e8ff880cb01048738f3880af496c1b68f7c805f019402b80bb005e027c2bd8b491f0e47d410e8815107221a447b814d203a4024033c7c307cd00be0328057017600cc02e85c501d215ec03380bd022606b424384ef070e1e6409e802f10f206440484113a58204a2074c06500ae02ec5a4857b01d244fc14c8807043a41344a58f7681d30a6407f812c8177017402080b71ea202ec7a092c101fe3cb205dc0410ade019e195822480af01949a08057008202dc8fa91a3102a364479a4057808203140338057016e156c98b85c10c0a3cb430792e903f620547a491a92875015e2e480571ace0632033c091163a3c82032c09d008237e458e8e3d00ca38548a88b491c11019604e80651c9206ac0208df9013a2c740d48e3c80cb01046fc809d163a38f426280651c12454470a84ef02be38b2032c0411bf22d2404e404181620314020806500ce02ec03280670afa145c7d840c7827e040205dc9410201019e02080671f82010403380bb1f7615e426392e100ce0104063806520923d948d18f9f00ba00ec7e3913f101e201c3f5904d032a47da05dc579018e019c02080c50586140405d832b1f55031e02080671c2a031c033804101d2439c7d592b11f7503a607e8064818f019c0208fc080cf031c03382811ffd031e03280fd0502447c403904d25d2390a04bc6ff111e15240c04067865605e488f4065808204a488f8807209a0194195936680cb025c0898041018a04a404e809f017a077c88f880f100e202c42b904d104a048409a82f70a5e01940989347018e233c4668865128a24ac96c83d901d2019c3838379174a194416c83a9084504c6020821b02510486ab480bc8227439c04e8097808244fc403904d25d204a2020c171022604f404b8807209a01042bd894b0b3602f2089c03b016a05c401d813102264a6405e411382e204c40d8809f0082201c8269347042615e4263880f0fd6017401d81210122044cab78012824314948e18121002506c60b884ef187e02f2098c1710262027c0b884ef07da02f2098c1710262004cac7807e826305c44078857008204c404f9049262e) (q (ReplayFast.packedGroup 6 0x82c18b80f100ce013c025823500ca00fc035849d03ae085c1688aef160e2b9a00fc0ab015a016200dc08f29c500463828ace801f1c0c02f4009813a002c06c809d036a02740058009000e04d41ba8bd28013002404e90e7013e006c097809d0022171405b90b10121002604e800b001202740f4809f001e00442d48007026a458c1ba801f005e208465184fd0ca20762017c09d000e04d48b18375003e00442e185b703d2027c005835b0b52034c157400f813a002c1ad8011000e04d4007802f0b6e170c33b82ae805f0274005800997a606d2003c02f000e00240cc806c801300bc0038077013e0d1409d800900b605041114077805e0024ab6805a805f00240058011012a00bc09780130022002c03b81e309fa4a3c04f85a9194619441ad845280ef004403b802f002216a409781e3104101d64398074812b2f4c03bc5c1013d002600485c50022027201ed341013d002604e81230016036400481e303c2029a004c00b21ce027c5e980110b8616dc004810d2541002600880090c16106c00580e321ce027c5e9856904fa16a418d86ed0ca2328c09740098016106c13e80e30636002c873809f17a6106c13e801117e216a4587838b014e1154651400382fe000c09788fd24f2202c00488250079000e280800300ed023e0bf885510ae209c401951900120a32046cad9233a2b6a042c0bf1791001600281ce80e3001466b406b800a37a2034c0051e21019e0028f0280cb0014769405d800a331202cc0051cad015e0028ec2809f001477d404b800a3b8a023c0051e1501160028f16807f00147784039800a3362003c005000d00de05381f502290046873800b00222f4c04f40118022439c4478553013e048c0474011805e439c008800b17a6003c099845c805f0364005401f8042075404a400b800a002a00dc03f008a008a00bc7b70a9615240a84005800a00bc01b80f5002e006c5a480cd102a21a458e801f0072011c0b98fde808f00bc002803701f217dc07a812d003615ec023801e807300bc002803701f217dc07a8b49025a2c7400d857b003e4f2c01c8047898a061201cc01b1f0e0c04804403780360d1400b8005005e020c062804f0b8a04240cb8ecf004b39ac01285ee805f016400d80051692007c01b84c50af600bc738821d030d00de01c80048037001400d8037007300bc0978b1d1d4d00de01b801b002e0014017812f01fe04b438489410a5605ec756403780d6006e0028107017a00142e290b9041615ac027801f0d920a940798aab02b604a200bc037000a006c0278017003e031410580a9022e00e407780bc807315ac0368071054a2aac0ac40378036005c07b80f11c59006e00d802f1ba60194002401b800a00bc040811e802f0014017834500362c7400b90e7023d005e2e48b1d018a48740848141002e0294225401b805e006c01b8dd280370d1400280c5003600dc08485c5032e2d8404240378102001200dc107000b00e4002801b02c2015c07b80f1006e33247fc8e3d2012011c07a8fba8073001400d805701ee03c401b809b007238b47ff80e901ea3eaa01cc00500ae006c04d816101e200dc07a80391c8640347e08047893a0784023403980ae006c00280f1013603d429580cb195246cc2d48161015600dc00f8069007238d470a821b257e12740f08815103222d44259349049e38840bb8051011900e6002852b0e0a15ec01c894a8037001402b80f100ae001407a801b1eca382402b800519923e1c01b800501d21c144868f8c8037012c02e8e2d006e015c002805d01ea006c70a405d806e044402b800511da097c0e980f50ac23ecc97f83e08097015c07b8004808f086c0bf8ccf25d1006e195804a800b019c094805700ba011c06380d127960a9400f857b0d92004c05e865b000a006a068c05d003e015c2bd86c9026a03bc05e8005139d0176068809d006e031c02b856b00ce007c02e812925d2205441c9307012207e4555812b002503460338482818f015c05dd315013d019e03380bd01e6015a054c0ed01e601b2042c345031e007c04281570bf613140c54067803e1b24002834500ce015c01b819d012201748fa8815102e097c87f88b50ffe04d49e580131a522d0c27e9053013d019e02b806701e604143cc80bd003e15ec0ce90892202252a033c01f0d921bc4079801c80af00bc0978515008200dc02b818f005e3734062801f067a15ec74b8ead1ba60cac26386bd129605a440a8e8b234614ac7538501105602a460340578a2a010401b801f005e3a5c7568e7f0d7a0e7c74591a31d4e03a40138dd28097044422340418e16243407e855d0a5603fc868804b00823c042f985b728c9012e1e683d100ad01060d29469077e3df201bc02f1cc200dc7a080f7016d00de05b8041009600dc974849d102a22d400f8f4919924f2c10787bb1ea2553479a404b809602da01bc02f1cc202dc01b80f523463d44796821b0a561c14078890d018e37e201bccc91e6a03dc7a88f41008200dc025c0f11bf1010602080f51e5901060178e60806f007c05b82d125d24d3c40d8f5710fa454c486401f8096019c2b080370206163c3db8549003e184a01bc0370a2a012a01bc03700ce012c0788e48806f408c02080370096019c66480bb01a23fdc28081030a9203e479f83711f52019c07a804a8207019c97c804a81f3) (ReplayFast.packedGroup 6 0xc6a010c22b0009007e06f80048033160400240178afe0012008c07b000900360168004800700140738003002204a2001c011003e0044001800d0269000e8318002801b001401080e300b604dca1d4003800a00840ea80e300b600440198003027a02cc40788070fd6412c00c809f02fa005c10b8957260e0ddc27e800d016e2cc42ef802300260bb4199933b026a0c9c183920b2392096c067837280470014010817d01c6016c01980b3101a212c4078857068a196c922828b20861d440438b39049d006600880230ac64bac00280e300b6008403f8063098e075401980b3101620943ff8807016e00649bc8111011213f413f91c30025008e00280e300b600840ea8033002202cc403904b0a1a4c1c89080b680430014075800501ba04ba00fc0030121006e00587cb0f1a091200cc00501c6016c01781288007001400c80e70005006606e800480070044001809f005200142e083450366038c20a87070a4a04342f585f502d606941df83bd2b15000e00c80030022006c3d987a7068a06cc086801f002f04f400b807e803f001430391eb1921006e3838011068a06cc086801b000a1604648869300fa11141d8401b8022181400f809f0006006c08c80e1002e0e5a00fc5c10ac6183200dc0050022006c00180e300b6006400f955100fd007e064801700f1006e2e28896803300440974003800a18141a280110366069c071805b06ea001c38085690172223c3db84371c8a04d4615830b0b52170432886d903a2027c65180af006e046401185810005005e00280e30aae016a008c0eb0009003e00280e500b5002e0568005800a020400590e70009002e007804b001603ec002400f80ae003c020800a801f0014007800b008e004400b80f100b1005e0ef93c3100e412c98380650c0a01140ef93c3101e215c005852d0aba1c140138161013200fc89e80670cb605ba008c00b0aba0ba4378804301e201640ef80b3101e445c403904b001603c402c81df1a9215f4021855d008a4c1c03280af0d6e44b465a8799007e26542f2821e801f011c007800b002e14b400d801100b1005e00d823f0201003e00d805900161c0c48680fd001e554402d40118aba1bfc00b8592801f017400740058016001402c805b0032015c010804f006200fc9e580f500ce012c0bf81e1003e0b2401a8011067a0fdc3828348806b016c00280590032015c010804f006200fc9e58067001603d4025849d00d9007e02d800500b2006402b8021009e00c401f93cb00ce002c07a804b093a01b402d800500b2006402b8021009e00c401f93cb00ce002c07a804b093a07840bf80510ac2007c061801107ee00d41478b008023002c2958cc9008e004456686f10a022434034403587ee0594a348b0080630084027801b008a002c6648047006a0b4432d803100ce083c0508e77229d00c600d804500163324023865b0042013c168838b24720f244278501209601a407a809b00964c1c032402181ee002a00cc00500b2041c00540058032013c02d800b00720014022855f0e06008402381bb163a147c07f803f00ae012c0bf811d2496019a010c00b0032013c02d8005008a0b0c8468068800b013c0058005008e0b0c4a08068800b013c005807119a62c7402b802100d2018c07f91a3009600fc0bf911f101e202c3f587ff02c60a3416582d30009008600580b1012d006600c80b1068a040200cc00b0aba0d1400c80450042012402340218032011402d908d00d21bfc28080308033016c00c8021262e011a010c019227e202c45b80330e0a0ba403481392421006689f880b116e019402f8057004217ec0198fe7003201a202fc033032e2c7402387051e020ba42d4921100d10066263801880b701ac65e809c8063157c3db8146805b15fc8c040198aee00b2003c0190036036c0948155012200540038083093a0d1400d80db02aa106c0eb84010062017c583892f00260b441a8805a80bf0054200849d00be0214a96405f806200540038083093a0d140aa841b220641e48b8801305a2085c5a8405b96f224bc5bd403190d6000612680010252004c018801502aa498c076809f012202742628354806300040518127040a052a000c0010033018405e4001802a055411f841b0ada016c003808302460d1424e8031000240041fb87b7003202fc56b8ae1084a0234398924280330a6c361866703e1000600a8007093a0d140aa823f00b6000402f80bf15960fe400c8b0080bf0d1411f8adb07f22dec00cc2d10031016e017800680630054003849d02aa106c1d29537076a52ac3918417012254b405f8073005f05fc05b4019806210440454015802a1cbc39187330e621cac00d856d0156180c3d583590afe04d41078612802b006c2b680ab00b604d418c8aaf17764f2c10787c3003200542a4854b29ba00bc1b5401580b604d418c8bbb002a006c10793cb155e088409a87c300be1b5c03b846708ca1d7c1f783a280ef53d420c848901ad017e09a87c306d5016e06f801a805f0b1c06a81c8803700bc02d806b006a002c07b80f5009e012c02f806700ee4ad401f82d10716006a03bc05f005e002c07b80f50096019c027849d00b601ac036c17f1a2607e4032405f801603d4025805b00d600bc10787c3001643ac30880650b5220da02dc0f1001500be00580572a522abc07b80f5022e))) (q (ReplayFast.packedGroup 4 0xec05a8001003e003c0148009002600ec017809f002e158c0088027101e009427091c30ca2346402940018df2002c000902f000212ec09480010976106c00a8021001100060058569000a00043db84450faa00ac00d80c100461c4a00fc01f005e02ea014c00902310096293805a8033067c02d4017809a016a009c0050145004600480e08017005c04940078aba0072002c01300fe009404f802f000a001c00540058a3200c42ef85db005a1a44012809f005e004400c8013000a016c01a877d12121a7c0ae84448017002c010402580164c4c9a5802880174794005802f013d002e10080190026001401681ad090e1714348920f06fe002a010c0830051004e010934b0025008604f802f000e004e097802102520094013803d001249dc0094025a682027c95c802700424d0404f802f00de04a4004850100aa00cc05884e5024a203c403880b114222fc3ff88b7221a34dc9088d25059205dc2d486510e9a0c548e29439026a050c1c3849d22c210d442293c728ee1dfc31f83d68043008402a84e50b8a065c012402189ca4d0404f802f0ad208042e281971a1a183c01094ce803b005c868400580ea0012001c0030039002e00583da806b002c60d403196620012017c005000604ea016cc91000900a6001810a804f000c05e40238006) (q (ReplayFast.packedGroup 1 0x400181ff04c60a6a003c009000e157404f4007803a027a002c007000a08fc000801f004100260008007005d001600c8001003e003c00480290026) (ReplayFast.packedGroup 0 0xe00340028129000e17042b18525001a17d40c4947b0cd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36793 : (runProg 6 (evenMask 217) (s36793,get4 s36793 0) p36793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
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
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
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
  intro h8 h21 h22 h38 h46 h47 h52 h55 h72 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,Z7664,(R u1 Z3 1)⟩,⟨(R u110 Z710 110),(R (R Z4344 u22 22) u112 112),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u21 Z1455 21),Z5528,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6769,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩⟩,⟨⟨Z139,Z3564,Z139,Z139⟩,⟨Z887,Z4616,Z887,Z887⟩,⟨(R u91 Z1584 91),Z6061,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z6947,Z2585,Z2585⟩⟩,⟨⟨(R u72 Z400 72),Z3762,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5077,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z1822,(R (R Z6228 u55 55) u119 119),Z1822,Z1822⟩,⟨(R u128 Z2900 128),Z7125,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z577,Z4126,Z577,Z577⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5323 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1997 101),Z6484,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z3118 57),Z7353,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,(R (R Z7774 u55 55) u119 119),(R u65 Z26 65)⟩,⟨(R u47 Z744 47),Z4404,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1504,(R (R Z5847 u112 112) u124 124),Z1504,Z1504⟩,⟨(R u47 Z2389 47),(R (R Z6804 u55 55) u119 119),(R u47 Z2389 47),(R u47 Z2389 47)⟩⟩,⟨⟨Z181,Z3603,Z181,Z181⟩,⟨Z928,Z4676,Z928,Z928⟩,⟨(R Z1629 u64 64),Z6105,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2683 116),Z6992,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1145 u85 85),Z5105,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u116 Z1856 116),(R (R Z6285 u55 55) u119 119),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2930 121),(R (R Z7186 u55 55) u119 119),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4176,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1356,Z5372,Z1356,Z1356⟩,⟨(R u121 Z2100 121),(R (R Z6562 u55 55) u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7423,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3449,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z783,Z4468,Z783,Z783⟩,⟨Z1532,Z5972,Z1532,Z1532⟩,⟨(R u57 Z2493 57),Z6853,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z293,Z3644,Z293,Z293⟩,⟨(R u91 Z977 91),(R Z4724 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1652 128),Z6132,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7050,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z488,Z3861,Z488,Z488⟩,⟨(R Z1199 u119 119),(R Z5165 u112 112),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1891 101),Z6320,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2948 57),(R (R Z7236 u55 55) u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z647,Z4230,Z647,Z647⟩,⟨(R u91 Z1381 91),(R Z5437 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),(R (R Z6704 u55 55) u119 119),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u110 Z3203 110),(R (R Z7459 u55 55) u119 119),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z811 72),Z4536,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1548,Z6018,Z1548,Z1548⟩,⟨(R Z2563 u52 52),(R (R Z6915 u55 55) u119 119),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u72 Z384 72),Z3691,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1018,(R Z4964 u22 22),Z1018,Z1018⟩,⟨Z1761,Z6185,Z1761,Z1761⟩,⟨Z2794,Z7079,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z522 27),Z3886,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1237 72),(R (R Z5215 u22 22) u112 112),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u101 Z1935 101),Z6370,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2999,Z7299,Z2999,Z2999⟩⟩,⟨⟨Z683,(R Z4288 u112 112),Z683,Z683⟩,⟨(R u27 Z1398 27),(R (R Z5474 u22 22) u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2222 u111 111),Z6738,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3317,Z7531,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R (R Z7695 u55 55) u119 119),(R u1 Z9 1)⟩,⟨Z714,(R Z4355 u22 22),Z714,Z714⟩,⟨(R u21 Z1467 21),(R Z5568 u112 112),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2322 101),(R (R Z6777 u55 55) u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R Z162 u8 8),Z3570,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z906 u22 22),Z4636,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1591 91),Z6066,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z6956,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z404 72),Z3778,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1133,(R Z5081 u112 112),Z1133,Z1133⟩,⟨(R (R Z1843 u44 44) u52 52),Z6238,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2904 116),Z7134,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z589 u44 44),Z4136,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1322,Z5338,Z1322,Z1322⟩,⟨(R (R Z2033 u8 8) u38 38),Z6494,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z3137 121),Z7362,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z753,Z4424,Z753,Z753⟩,⟨Z1512,Z5923,Z1512,Z1512⟩,⟨(R u47 Z2395 47),Z6821,(R u47 Z2395 47),(R u47 Z2395 47)⟩⟩,⟨⟨Z191,Z3616,Z191,Z191⟩,⟨Z932,(R Z4684 u124 124),Z932,Z932⟩,⟨Z1634,Z6109,Z1634,Z1634⟩,⟨(R u116 Z2692 116),Z7001,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z463,Z3830,Z463,Z463⟩,⟨(R u21 Z1150 21),Z5123,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u116 Z1860 116),Z6294,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2934 121),Z7194,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,Z4188,Z621,Z621⟩,⟨(R u27 Z1363 27),(R Z5416 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2117,Z6590,Z2117,Z2117⟩,⟨(R u128 Z3188 128),Z7431,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z790,(R Z4488 u112 112),Z790,Z790⟩,⟨Z1536,Z5984,Z1536,Z1536⟩,⟨(R u121 Z2523 121),(R (R Z6881 u55 55) u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3654,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z989,(R Z4906 u22 22),Z989,Z989⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6137,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2753,Z7057,Z2753,Z2753⟩⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,⟨Z1208,(R (R Z5175 u112 112) u124 124),Z1208,Z1208⟩,⟨(R u101 Z1895 101),(R (R Z6341 u55 55) u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2952 57),(R (R Z7246 u55 55) u119 119),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z666,(R Z4244 u124 124),Z666,Z666⟩,⟨(R u91 Z1385 91),(R Z5443 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2158 108),Z6720,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u128 Z3241 128),Z7502,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3519,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u72 Z820 72),Z4556,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1552,(R (R Z6022 u55 55) u119 119),Z1552,Z1552⟩,⟨(R u116 Z2570 116),Z6922,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u72 Z388 72),Z3707,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1026,(R Z5058 u22 22),Z1026,Z1026⟩,⟨Z1786,Z6190,Z1786,Z1786⟩,⟨Z2802,Z7085,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z546 91),Z4068,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u72 Z1241 72),(R (R Z5219 u22 22) u124 124),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z6393 u55 55) u119 119),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7312,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z698,Z4300,Z698,Z698⟩,⟨(R u27 Z1402 27),(R (R Z5488 u22 22) u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2264 108),(R (R Z6746 u55 55) u119 119),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3325,(R (R Z7544 u55 55) u119 119),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R (R Z7730 u55 55) u119 119),(R u1 Z17 1)⟩,⟨Z718,(R Z4368 u22 22),Z718,Z718⟩,⟨(R Z1494 u85 85),(R Z5633 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u110 Z2378 110) u112 112),Z6785,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩⟩,⟨⟨(R Z167 u8 8),Z3577,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z911,(R Z4650 u112 112),Z911,Z911⟩,⟨(R u91 Z1598 91),Z6092,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2623 116),Z6973,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3786,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1137,(R Z5090 u22 22),Z1137,Z1137⟩,⟨Z1848,Z6250,Z1848,Z1848⟩,⟨(R u57 Z2917 57),(R (R Z7143 u55 55) u119 119),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4150,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1331,(R Z5349 u124 124),Z1331,Z1331⟩,⟨(R u72 Z2056 72),(R (R Z6525 u55 55) u119 119),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z3144 121),(R (R Z7375 u55 55) u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨Z764,Z4440,Z764,Z764⟩,⟨(R Z1521 u22 22),Z5958,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u47 Z2403 47),Z6830,(R u47 Z2403 47),(R u47 Z2403 47)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z936,Z4692,Z936,Z936⟩,⟨(R u128 Z1642 128),Z6114,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7034 u55 55) u119 119),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z475,Z3835,Z475,Z475⟩,⟨(R u21 Z1160 21),Z5139,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1878 37),Z6303,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2940 121),Z7207,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z630,Z4207,Z630,Z630⟩,⟨(R u27 Z1368 27),(R Z5420 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2139 u44 44) u46 46),(R (R Z6596 u55 55) u119 119),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u128 Z3195 128),Z7441,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z799 u8 8),Z4500,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1540,Z5991,Z1540,Z1540⟩,⟨Z2541,Z6890,Z2541,Z2541⟩⟩,⟨⟨(R u72 Z332 72),Z3661,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1001,(R Z4922 u22 22),Z1001,Z1001⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R (R Z2777 u22 22) u38 38),Z7065,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z508,Z3875,Z508,Z508⟩,⟨(R (R Z1224 u8 8) u22 22),Z5197,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1899 101),Z6353,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2956 57),(R (R Z7255 u55 55) u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z671,(R Z4256 u22 22),Z671,Z671⟩,⟨(R u91 Z1390 91),(R Z5452 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2162 110),Z6728,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u128 Z3299 128),(R (R Z7510 u55 55) u119 119),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4572,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1559 27),Z6038,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2577,(R (R Z6930 u55 55) u119 119),Z2577,Z2577⟩⟩,⟨⟨(R u72 Z392 72),Z3713,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u116 Z1030 116),Z5065,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1799,Z6202,Z1799,Z1799⟩,⟨Z2859,(R (R Z7093 u55 55) u119 119),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z555 91),Z4092,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1247 72),(R Z5294 u112 112),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u37 Z1959 37),Z6452,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7334,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z702,Z4312,Z702,Z702⟩,⟨(R u91 Z1422 91),(R Z5498 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6754,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨Z3339,(R (R Z7641 u55 55) u119 119),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,Z7745,(R u65 Z21 65)⟩,⟨(R u47 Z731 47),Z4382,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R Z1499 u85 85),(R Z5656 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u47 Z2383 47),Z6796,(R u47 Z2383 47),(R u47 Z2383 47)⟩⟩,⟨⟨Z175,Z3593,Z175,Z175⟩,⟨Z921,(R Z4660 u112 112),Z921,Z921⟩,⟨Z1614,(R (R Z6096 u55 55) u119 119),Z1614,Z1614⟩,⟨(R u116 Z2676 116),Z6982,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1141,(R Z5098 u22 22),Z1141,Z1141⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6261,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2925 57),Z7176,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z605,(R Z4164 u112 112),Z605,Z605⟩,⟨Z1350,Z5361,Z1350,Z1350⟩,⟨(R u57 Z2074 57),Z6538,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3158,Z7402,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3443,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z774 u111 111),Z4452,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1528,Z5965,Z1528,Z1528⟩,⟨(R u47 Z2444 47),Z6840,(R u47 Z2444 47),(R u47 Z2444 47)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3637,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z964 91),Z4708,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1647 128),Z6124,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u37 Z2706 37),Z7042,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z482,Z3854,Z482,Z482⟩,⟨(R Z1195 u85 85),Z5146,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1885 37),Z6312,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2944 121),Z7228,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4220,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1377 27),(R Z5431 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),(R (R Z6623 u55 55) u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u128 Z3199 128),Z7450,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z805 72),Z4520,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1544,Z5998,Z1544,Z1544⟩,⟨Z2559,Z6905,Z2559,Z2559⟩⟩,⟨⟨(R u72 Z380 72),Z3668,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1012 u52 52),(R Z4954 u22 22),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1736,(R (R Z6164 u55 55) u119 119),Z1736,Z1736⟩,⟨Z2786,Z7071,Z2786,Z2786⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1232,(R Z5210 u22 22),Z1232,Z1232⟩,⟨(R u101 Z1904 101),Z6362,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2979 121),Z7269,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z676,Z4271,Z676,Z676⟩,⟨Z1394,(R Z5462 u22 22),Z1394,Z1394⟩,⟨(R Z2194 u44 44),Z6733,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7522,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u65 Z866 65),Z4588,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z6048,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2581 116),Z6936,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u72 Z396 72),Z3752,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u116 Z1035 116),(R Z5073 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1815,Z6223,Z1815,Z1815⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7115,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z566,(R Z4112 u124 124),Z566,Z566⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5315 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1971 37),Z6460,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z3106 57),Z7343,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4324 u22 22),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1428 91),(R (R Z5507 u22 22) u124 124),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R Z6762 u55 55) u119 119),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨Z3347,(R (R Z7650 u55 55) u119 119),Z3347,Z3347⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R (R Z7665 u55 55) u119 119),(R u1 Z5 1)⟩,⟨Z711,(R Z4346 u22 22),Z711,Z711⟩,⟨(R u21 Z1456 21),Z5532,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6770,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩⟩,⟨⟨Z141,Z3566,Z141,Z141⟩,⟨Z898,(R Z4624 u112 112),Z898,Z898⟩,⟨(R u91 Z1585 91),Z6062,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,Z6949,Z2586,Z2586⟩⟩,⟨⟨(R u72 Z401 72),Z3763,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5078,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z1825,Z6233,Z1825,Z1825⟩,⟨Z2901,(R (R Z7126 u55 55) u119 119),Z2901,Z2901⟩⟩,⟨⟨Z579,Z4128,Z579,Z579⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5327,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2009 u111 111) u119 119),(R (R Z6485 u55 55) u119 119),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,⟨(R u57 Z3123 57),Z7354,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R (R Z7794 u55 55) u119 119),(R u65 Z27 65)⟩,⟨Z745,Z4408,Z745,Z745⟩,⟨Z1506,Z5882,Z1506,Z1506⟩,⟨(R u47 Z2390 47),Z6818,(R u47 Z2390 47),(R u47 Z2390 47)⟩⟩,⟨⟨(R u72 Z184 72),Z3613,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z929,Z4678,Z929,Z929⟩,⟨(R Z1630 u64 64),Z6106,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2685 116),Z6993,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨(R Z1146 u85 85),Z5111,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1857,(R (R Z6286 u55 55) u119 119),Z1857,Z1857⟩,⟨(R u121 Z2931 121),Z7188,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4178 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1357,(R Z5401 u112 112),Z1357,Z1357⟩,⟨(R u121 Z2102 121),(R (R Z6564 u55 55) u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7424,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z784,Z4472,Z784,Z784⟩,⟨Z1533,Z5973,Z1533,Z1533⟩,⟨(R u57 Z2497 57),(R (R Z6854 u55 55) u119 119),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z298,Z3645,Z298,Z298⟩,⟨(R u91 Z980 91),(R Z4728 u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z6133,Z1653,Z1653⟩,⟨(R u101 Z2732 101),(R (R Z7051 u55 55) u119 119),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z497,Z3862,Z497,Z497⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z5169 u124 124),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z1892 101),Z6337,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2949 57),Z7238,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z656,Z4232,Z656,Z656⟩,⟨(R u91 Z1382 91),(R Z5439 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6716,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u110 Z3204 110),Z7465,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3514,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u72 Z814 72),Z4540,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1549,Z6019,Z1549,Z1549⟩,⟨(R Z2565 u52 52),Z6918,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u72 Z385 72),Z3692,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u116 Z1019 116),Z4975,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1763,Z6186,Z1763,Z1763⟩,⟨Z2797,(R (R Z7080 u55 55) u119 119),Z2797,Z2797⟩⟩,⟨⟨Z534,Z4056,Z534,Z534⟩,⟨Z1238,(R Z5216 u22 22),Z1238,Z1238⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6371,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7304,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z685,Z4290,Z685,Z685⟩,⟨(R u27 Z1399 27),(R Z5477 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2251 108),Z6739,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3319,Z7536,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,Z7702,(R u1 Z10 1)⟩,⟨(R u110 Z715 110),(R Z4356 u22 22),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1470,(R Z5581 u124 124),Z1470,Z1470⟩,⟨(R u110 Z2374 110),Z6779,(R u110 Z2374 110),(R u110 Z2374 110)⟩⟩,⟨⟨(R Z163 u8 8),Z3572,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z908 u22 22),(R Z4640 u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1592 91),Z6068,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2615 u52 52) u55 55),(R (R Z6957 u55 55) u119 119),(R (R Z2615 u52 52) u55 55),(R (R Z2615 u52 52) u55 55)⟩⟩,⟨⟨(R u72 Z405 72),Z3780,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1134,Z5084,Z1134,Z1134⟩,⟨Z1845,Z6245,Z1845,Z1845⟩,⟨(R u128 Z2905 128),(R (R Z7135 u55 55) u119 119),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z590 u44 44),Z4140,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1324,Z5340,Z1324,Z1324⟩,⟨(R (R Z2034 u8 8) u38 38),Z6496,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z3138 121),Z7367,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z755,Z4428,Z755,Z755⟩,⟨Z1513,(R (R Z5946 u55 55) u119 119),Z1513,Z1513⟩,⟨(R u47 Z2398 47),Z6826,(R u47 Z2398 47),(R u47 Z2398 47)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3617,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z933,Z4686,Z933,Z933⟩,⟨Z1635,Z6110,Z1635,Z1635⟩,⟨(R (R u116 Z2694 116) u124 124),Z7006,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z469,Z3831,Z469,Z469⟩,⟨(R u21 Z1151 21),Z5127,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6296,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2935 121),Z7199,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z622,Z4192,Z622,Z622⟩,⟨(R u27 Z1364 27),Z5417,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2126,(R (R Z6593 u55 55) u119 119),Z2126,Z2126⟩,⟨(R u110 Z3192 110),(R (R Z7432 u55 55) u119 119),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3472,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z793,Z4490,Z793,Z793⟩,⟨Z1537,Z5986,Z1537,Z1537⟩,⟨(R u121 Z2525 121),Z6884,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3656,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z992,Z4910,Z992,Z992⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6138,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2754,Z7058,Z2754,Z2754⟩⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,⟨Z1210,(R Z5177 u112 112),Z1210,Z1210⟩,⟨(R u101 Z1896 101),(R (R Z6342 u55 55) u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2953 57),Z7248,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z668,Z4248,Z668,Z668⟩,⟨(R u91 Z1387 91),(R Z5444 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2159 108),Z6721,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z3263 u111 111) u119 119),Z7503,(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z826 u112 112),Z4560,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1553,(R (R Z6024 u55 55) u119 119),Z1553,Z1553⟩,⟨(R u116 Z2571 116),Z6923,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u72 Z389 72),Z3708,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1027,Z5059,Z1027,Z1027⟩,⟨Z1787,Z6191,Z1787,Z1787⟩,⟨Z2803,Z7086,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z548 91),Z4072,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u72 Z1243 72),(R Z5221 u22 22),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R Z6394 u55 55) u119 119),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7318 u55 55) u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z699,(R Z4303 u124 124),Z699,Z699⟩,⟨(R u27 Z1403 27),(R (R Z5490 u22 22) u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6748,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,⟨Z3326,(R (R Z7564 u55 55) u119 119),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,Z7733,(R (R u1 Z18 1) u5 5)⟩,⟨Z724,Z4372,Z724,Z724⟩,⟨(R Z1495 u85 85),(R Z5634 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u110 Z2379 110) u112 112),Z6790,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩⟩,⟨⟨(R u72 Z172 72),Z3579,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z914,(R Z4652 u112 112),Z914,Z914⟩,⟨Z1603,(R (R Z6093 u55 55) u119 119),Z1603,Z1603⟩,⟨(R u116 Z2630 116),Z6974,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3787,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1138,(R Z5091 u22 22),Z1138,Z1138⟩,⟨(R u108 Z1849 108),Z6252,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2918 57),Z7149,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z602,Z4152,Z602,Z602⟩,⟨Z1344,Z5350,Z1344,Z1344⟩,⟨(R Z2058 u112 112),(R (R Z6526 u55 55) u119 119),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z3149 121),(R (R Z7395 u55 55) u119 119),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3436,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z771,(R Z4444 u112 112),Z771,Z771⟩,⟨(R Z1525 u22 22),Z5960,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u47 Z2404 47),Z6836,(R u47 Z2404 47),(R u47 Z2404 47)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3632,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z941 27),Z4696,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,Z6116,Z1644,Z1644⟩,⟨(R (R u116 Z2698 116) u124 124),Z7037,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z478,Z3837,Z478,Z478⟩,⟨(R Z1173 u55 55),(R Z5141 u112 112),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u37 Z1879 37),Z6305,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2941 121),Z7212,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z634,Z4208,Z634,Z634⟩,⟨(R u27 Z1369 27),(R Z5421 u22 22),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6618,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u128 (R u110 Z3196 110) 128),(R (R Z7442 u55 55) u119 119),(R u128 (R u110 Z3196 110) 128),(R u128 (R u110 Z3196 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z801 u8 8),(R Z4504 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1541,Z5994,Z1541,Z1541⟩,⟨Z2547,Z6892,Z2547,Z2547⟩⟩,⟨⟨(R u72 Z334 72),Z3663,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1003,(R Z4937 u22 22),Z1003,Z1003⟩,⟨Z1726,(R (R Z6161 u55 55) u119 119),Z1726,Z1726⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7066 u55 55) u119 119),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z509,Z3876,Z509,Z509⟩,⟨(R (R Z1225 u8 8) u22 22),Z5206,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1901 101),Z6354,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2972,Z7257,Z2972,Z2972⟩⟩,⟨⟨Z672,Z4260,Z672,Z672⟩,⟨(R u91 Z1391 91),(R Z5454 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2170,(R (R Z6729 u55 55) u119 119),Z2170,Z2170⟩,⟨(R u128 Z3305 128),Z7512,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4576,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1560 27),Z6040,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2578 116),Z6932,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u72 Z393 72),Z3716,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u116 Z1031 116),(R Z5066 u112 112),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1812,Z6203,Z1812,Z1812⟩,⟨Z2875,Z7108,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z557 91),(R Z4096 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1249,(R (R Z5295 u112 112) u124 124),Z1249,Z1249⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6454,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7335,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z703,(R Z4314 u22 22),Z703,Z703⟩,⟨(R u91 Z1423 91),(R (R Z5503 u22 22) u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6755,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,⟨Z3340,Z7643,Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R (R Z7746 u55 55) u119 119),(R u65 Z22 65)⟩,⟨(R u47 Z733 47),Z4384,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1500,(R Z5691 u112 112),Z1500,Z1500⟩,⟨(R u47 Z2385 47),Z6797,(R u47 Z2385 47),(R u47 Z2385 47)⟩⟩,⟨⟨Z176,Z3596,Z176,Z176⟩,⟨Z922,(R (R Z4664 u112 112) u124 124),Z922,Z922⟩,⟨Z1617,Z6101,Z1617,Z1617⟩,⟨(R u116 Z2677 116),Z6983,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1142 u85 85),(R (R Z5099 u22 22) u124 124),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1853 108),Z6262,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2927 57),Z7178,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4166,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1351,Z5362,Z1351,Z1351⟩,⟨(R u57 Z2080 57),Z6558,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7403,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3445,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z775 u111 111),Z4456,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1529,Z5966,Z1529,Z1529⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z6845,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z284 72),Z3639,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z967 91),(R Z4712 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1648 128),Z6125,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u37 Z2708 37),Z7043,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z483,Z3858,Z483,Z483⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5154 u124 124),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6314,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2945 121),Z7229,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4224,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1378 91),(R Z5432 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),(R (R Z6624 u55 55) u119 119),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u128 (R u110 Z3200 110) 128),(R (R Z7451 u55 55) u119 119),(R u128 (R u110 Z3200 110) 128),(R u128 (R u110 Z3200 110) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3508,Z88,Z88⟩,⟨Z806,(R Z4528 u112 112),Z806,Z806⟩,⟨Z1545,Z5999,Z1545,Z1545⟩,⟨Z2560,Z6906,Z2560,Z2560⟩⟩,⟨⟨(R u72 Z381 72),Z3670,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1013 u52 52),(R Z4955 u22 22),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1737 u38 38),Z6170,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2788,Z7072,Z2788,Z2788⟩⟩,⟨⟨(R u27 Z515 27),Z3882,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u72 Z1233 72),(R Z5212 u22 22),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1932 101),Z6364,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2980 121),(R (R Z7270 u55 55) u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z677,Z4272,Z677,Z677⟩,⟨(R u27 Z1395 27),(R Z5469 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2198 108),Z6734,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u128 (R Z3314 u112 112) 128),Z7523,(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z878 u85 85),(R Z4596 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),Z6054,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2582 116),Z6938,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u72 Z397 72),Z3756,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1036,Z5074,Z1036,Z1036⟩,⟨Z1817,Z6224,Z1817,Z1817⟩,⟨(R u116 Z2897 116),(R (R Z7116 u55 55) u119 119),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z567,Z4116,Z567,Z567⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5316 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6461,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 Z3110 57),Z7344,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4328 u22 22),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1446 u124 124),Z5510,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6765,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3351,Z7652,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,(R (R Z7685 u55 55) u119 119),(R u1 Z6 1)⟩,⟨(R u110 Z712 110),(R Z4348 u22 22),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u21 Z1461 21),Z5536,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6771,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩⟩,⟨⟨Z149,Z3568,Z149,Z149⟩,⟨(R Z904 u22 22),Z4626,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1586 91),Z6063,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z6950,Z2587,Z2587⟩⟩,⟨⟨(R u72 Z402 72),Z3775,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5079,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1831,Z6234,Z1831,Z1831⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7128,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z582,(R Z4132 u22 22),Z582,Z582⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5328,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2011,(R (R Z6486 u55 55) u119 119),Z2011,Z2011⟩,⟨(R u121 Z3132 121),Z7359,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,(R (R Z7815 u55 55) u119 119),(R u65 Z28 65)⟩,⟨Z751,(R Z4412 u124 124),Z751,Z751⟩,⟨Z1507,Z5890,Z1507,Z1507⟩,⟨(R u47 Z2391 47),Z6819,(R u47 Z2391 47),(R u47 Z2391 47)⟩⟩,⟨⟨(R u72 Z185 72),Z3614,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z930,Z4680,Z930,Z930⟩,⟨(R Z1631 u64 64),Z6107,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2686 116),Z6998,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨Z1147,Z5115,Z1147,Z1147⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6288 u55 55) u119 119),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2932 121),Z7191,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z612,(R Z4180 u124 124),Z612,Z612⟩,⟨Z1358,(R Z5412 u124 124),Z1358,Z1358⟩,⟨(R u121 Z2106 121),Z6570,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u128 Z3186 128),Z7425,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z787,Z4476,Z787,Z787⟩,⟨Z1534,Z5974,Z1534,Z1534⟩,⟨(R u121 Z2516 121),Z6860,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z300,Z3651,Z300,Z300⟩,⟨(R u91 Z982 91),Z4732,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6134,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2734 101),Z7054,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z498,Z3863,Z498,Z498⟩,⟨Z1201,Z5171,Z1201,Z1201⟩,⟨(R u101 Z1893 101),Z6338,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2950 57),Z7239,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z660,Z4236,Z660,Z660⟩,⟨(R u91 Z1383 91),(R (R Z5440 u22 22) u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6717,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨Z3211,(R (R Z7466 u55 55) u119 119),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3515,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z815,(R Z4544 u124 124),Z815,Z815⟩,⟨Z1550,Z6020,Z1550,Z1550⟩,⟨(R Z2567 u52 52),Z6920,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u72 Z386 72),Z3694,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u116 Z1022 116),(R Z4988 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1765,Z6188,Z1765,Z1765⟩,⟨Z2800,Z7083,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z541 91),(R Z4064 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1239 72),(R Z5217 u22 22),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z1937 101),Z6372,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7305 u55 55) u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z688,Z4292,Z688,Z688⟩,⟨(R u27 Z1400 27),(R Z5480 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2253 108),Z6740,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3321,(R (R Z7537 u55 55) u119 119),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R (R Z7703 u55 55) u119 119),(R u1 Z15 1)⟩,⟨(R u110 Z716 110),(R (R Z4360 u22 22) u124 124),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1476,(R Z5591 u112 112),Z1476,Z1476⟩,⟨(R (R u110 Z2376 110) u112 112),Z6782,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩⟩,⟨⟨(R Z164 u8 8),Z3574,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z909 u22 22),Z4644,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u91 Z1596 91),Z6070,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2616 u52 52) u55 55),Z6971,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨Z406,Z3782,Z406,Z406⟩,⟨Z1135,Z5086,Z1135,Z1135⟩,⟨(R u108 Z1846 108),Z6246,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2915 57),Z7137,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4144,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1329,Z5341,Z1329,Z1329⟩,⟨(R (R Z2035 u8 8) u38 38),Z6498,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z3142 121),(R (R Z7368 u55 55) u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3432,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z758,Z4432,Z758,Z758⟩,⟨Z1516,Z5954,Z1516,Z1516⟩,⟨(R u47 Z2401 47),(R (R Z6827 u55 55) u119 119),(R u47 Z2401 47),(R u47 Z2401 47)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3618,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z934,Z4688,Z934,Z934⟩,⟨(R u128 Z1636 128),Z6112,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7007 u55 55) u119 119),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z471,Z3832,Z471,Z471⟩,⟨Z1154,(R Z5131 u112 112),Z1154,Z1154⟩,⟨(R u108 Z1862 108),Z6301,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2936 121),(R (R Z7200 u55 55) u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z624,Z4200,Z624,Z624⟩,⟨(R u27 Z1365 27),(R Z5418 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2137,(R (R Z6594 u55 55) u119 119),Z2137,Z2137⟩,⟨Z3193,Z7434,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3475,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z796,Z4492,Z796,Z796⟩,⟨Z1538,Z5989,Z1538,Z1538⟩,⟨(R u121 Z2529 121),Z6887,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z326 u5 5),Z3658,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z995,Z4911,Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6140,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2764,Z7059,Z2764,Z2764⟩⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,⟨Z1219,(R Z5191 u124 124),Z1219,Z1219⟩,⟨(R u101 Z1897 101),(R (R Z6343 u55 55) u119 119),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2954 57),Z7249,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z669,Z4252,Z669,Z669⟩,⟨(R u91 Z1388 91),(R (R Z5447 u22 22) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2160 110),Z6722,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u128 Z3292 128),Z7504,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z830,(R Z4564 u112 112),Z830,Z830⟩,⟨(R u27 Z1554 27),Z6030,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2573,Z6924,Z2573,Z2573⟩⟩,⟨⟨(R u72 Z390 72),Z3710,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u116 Z1028 116),Z5061,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1788,Z6194,Z1788,Z1788⟩,⟨Z2804,Z7087,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z550 91),Z4080,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1244 72),Z5223,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z1941 101),Z6449,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7332,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z700,(R Z4304 u124 124),Z700,Z700⟩,⟨(R u27 Z1404 27),(R (R (R Z5491 u22 22) u112 112) u124 124),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6750,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3327,Z7634,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3384,Z7738,(R u65 Z19 65)⟩,⟨Z726,Z4376,Z726,Z726⟩,⟨Z1496,(R Z5636 u112 112),Z1496,Z1496⟩,⟨(R u110 Z2380 110),(R (R Z6791 u55 55) u119 119),(R u110 Z2380 110),(R u110 Z2380 110)⟩⟩,⟨⟨(R u72 Z173 72),Z3589,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z918,(R Z4656 u112 112),Z918,Z918⟩,⟨Z1606,(R (R Z6094 u55 55) u119 119),Z1606,Z1606⟩,⟨(R Z2646 u119 119),Z6979,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u1 Z424 1),Z3789,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1139,(R Z5092 u22 22),Z1139,Z1139⟩,⟨(R u116 Z1850 116),Z6254,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2923 57),(R (R Z7150 u55 55) u119 119),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z603,Z4154,Z603,Z603⟩,⟨Z1347,Z5352,Z1347,Z1347⟩,⟨(R u57 Z2067 57),Z6534,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3150 121),Z7399,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z772 u111 111),Z4446,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1526 u22 22),Z5962,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u47 Z2406 47),(R (R Z6837 u55 55) u119 119),(R u47 Z2406 47),(R u47 Z2406 47)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3633,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z945 27),(R Z4700 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1645 128),Z6121,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7039,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z480,Z3840,Z480,Z480⟩,⟨Z1180,Z5142,Z1180,Z1180⟩,⟨(R u37 Z1880 37),Z6306,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2942 121),(R (R Z7213 u55 55) u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z637,Z4212,Z637,Z637⟩,⟨(R u27 Z1371 27),(R (R Z5424 u22 22) u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z6621 u55 55) u119 119),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u128 Z3197 128),Z7444,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z802 u8 8),Z4508,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1542,Z5996,Z1542,Z1542⟩,⟨Z2551,Z6898,Z2551,Z2551⟩⟩,⟨⟨(R u72 Z335 72),Z3665,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1006,Z4946,Z1006,Z1006⟩,⟨(R Z1734 u38 38),(R (R Z6162 u55 55) u119 119),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7068,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5208 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1902 101),Z6357,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2977 121),Z7262,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z673,Z4264,Z673,Z673⟩,⟨(R u91 Z1392 91),(R (R Z5457 u22 22) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2181 47),Z6731,(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z7513,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4580 u124 124),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1564 27),Z6042,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2579 116),Z6934,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u72 Z394 72),Z3719,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u116 Z1033 116),(R Z5070 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1813,Z6221,Z1813,Z1813⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),Z7109,(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u91 Z558 91),Z4098,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,(R Z5313 u22 22),Z1254,Z1254⟩,⟨(R u37 Z1962 37),Z6456,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7340,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4316 u22 22),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u91 Z1425 91),(R Z5504 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6756,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,⟨Z3341,Z7644,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R (R Z7766 u55 55) u119 119),(R u65 Z23 65)⟩,⟨(R u47 Z739 47),Z4388,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1501,(R Z5736 u112 112),Z1501,Z1501⟩,⟨(R u47 Z2386 47),Z6798,(R u47 Z2386 47),(R u47 Z2386 47)⟩⟩,⟨⟨(R u72 Z179 72),Z3599,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z924,(R Z4668 u112 112),Z924,Z924⟩,⟨Z1620,Z6102,Z1620,Z1620⟩,⟨(R u116 Z2679 116),Z6989,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3811,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1143 u85 85),(R Z5100 u22 22),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1854 116),Z6264,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2928 57),Z7180,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4168,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1354,(R Z5370 u124 124),Z1354,Z1354⟩,⟨(R u121 Z2093 121),Z6560,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3180 u64 64),Z7408,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3446,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z776 u111 111),(R Z4460 u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1530,Z5968,Z1530,Z1530⟩,⟨Z2488,(R (R Z6846 u55 55) u119 119),Z2488,Z2488⟩⟩,⟨⟨(R u72 Z285 72),Z3641,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z970 91),Z4716,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1650 128),Z6126,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7044,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z484,Z3859,Z484,Z484⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z5162 u124 124),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1889 101),Z6317,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2946,Z7230,Z2946,Z2946⟩⟩,⟨⟨(R Z643 u5 5),(R Z4227 u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1379 91),(R Z5433 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2148 110),(R (R Z6701 u55 55) u119 119),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u110 Z3201 110),Z7453,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z808 72),Z4530,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1546,Z6000,Z1546,Z1546⟩,⟨Z2561,Z6907,Z2561,Z2561⟩⟩,⟨⟨(R u72 Z382 72),Z3689,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1014 u52 52),(R Z4956 u22 22),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1759,Z6173,Z1759,Z1759⟩,⟨Z2790,Z7073,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z518 27),Z3883,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1235 72),(R Z5213 u22 22),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6366,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z2981 121),(R (R Z7290 u55 55) u119 119),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z679,Z4276,Z679,Z679⟩,⟨(R u27 Z1396 27),(R (R Z5470 u22 22) u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2200 108),Z6736,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u128 (R (R Z3315 u112 112) u124 124) 128),Z7528,(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z883,Z4608,Z883,Z883⟩,⟨(R u27 Z1571 27),Z6056,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2583 116),Z6943,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u72 Z398 72),Z3757,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5075,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1818,(R (R Z6225 u55 55) u119 119),Z1818,Z1818⟩,⟨(R u116 Z2898 116),Z7118,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z570,Z4120,Z570,Z570⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5317 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1985 101),Z6462,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z3111 57),Z7350,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z708,(R Z4332 u22 22),Z708,Z708⟩,⟨Z1447,Z5517,Z1447,Z1447⟩,⟨(R u37 Z2294 37),Z6767,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3352,Z7657,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z7688,(R u1 Z7 1)⟩,⟨(R u110 Z713 110),(R Z4352 u22 22),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u21 Z1462 21),(R Z5544 u112 112),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u101 Z2320 101),Z6776,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z161,Z3569,Z161,Z161⟩,⟨(R Z905 u22 22),Z4628,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u91 Z1590 91),Z6064,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,Z6951,Z2592,Z2592⟩⟩,⟨⟨(R u72 Z403 72),Z3776,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1132,Z5080,Z1132,Z1132⟩,⟨(R (R Z1842 u44 44) u52 52),Z6237,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7129,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R Z588 u44 44),Z4134,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1307,Z5329,Z1307,Z1307⟩,⟨Z2028,(R (R Z6488 u55 55) u119 119),Z2028,Z2028⟩,⟨(R u121 Z3136 121),(R (R Z7360 u55 55) u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z752,Z4416,Z752,Z752⟩,⟨Z1510,Z5894,Z1510,Z1510⟩,⟨(R u47 Z2392 47),Z6820,(R u47 Z2392 47),(R u47 Z2392 47)⟩⟩,⟨⟨(R u72 Z186 72),Z3615,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z931,(R Z4682 u124 124),Z931,Z931⟩,⟨(R Z1632 u64 64),Z6108,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2689 116),(R (R Z6999 u55 55) u119 119),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z462,Z3828,Z462,Z462⟩,⟨Z1148,(R Z5120 u112 112),Z1148,Z1148⟩,⟨(R u108 Z1859 108),Z6293,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2933 121),Z7192,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨(R u27 Z1362 27),(R Z5415 u124 124),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2112,Z6572,Z2112,Z2112⟩,⟨(R u128 (R u110 Z3187 110) 128),Z7426,(R u128 (R u110 Z3187 110) 128),(R u128 (R u110 Z3187 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3469,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z789,Z4480,Z789,Z789⟩,⟨Z1535,Z5982,Z1535,Z1535⟩,⟨(R u121 Z2519 121),(R (R Z6861 u55 55) u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3652,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z985,Z4905,Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6136,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2748 u85 85) u119 119),Z7056,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z499,Z3864,Z499,Z499⟩,⟨Z1206,(R Z5174 u112 112),Z1206,Z1206⟩,⟨(R u101 Z1894 101),Z6339,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2951 57),Z7245,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z665,Z4240,Z665,Z665⟩,⟨(R u91 Z1384 91),(R Z5441 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2157 108),Z6719,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3233 u55 55) u64 64),(R (R Z7486 u55 55) u119 119),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u72 Z817 72),Z4548,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1551,(R (R Z6021 u55 55) u119 119),Z1551,Z1551⟩,⟨(R u116 Z2568 116),Z6921,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u72 Z387 72),Z3696,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u116 Z1025 116),Z5057,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1773,Z6189,Z1773,Z1773⟩,⟨Z2801,Z7084,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z544 91),Z4066,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1240,(R Z5218 u22 22),Z1240,Z1240⟩,⟨(R u101 Z1938 101),Z6390,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7310,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z694 u46 46),Z4296,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u27 Z1401 27),(R Z5487 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2258 108),Z6745,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3322,Z7543,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R (R Z7710 u55 55) u119 119),(R u1 Z16 1)⟩,⟨(R u110 Z717 110),(R Z4364 u22 22),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1483,(R Z5601 u112 112),Z1483,Z1483⟩,⟨(R (R u110 Z2377 110) u112 112),Z6783,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩⟩,⟨⟨(R Z166 u8 8),Z3575,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z910,Z4648,Z910,Z910⟩,⟨(R u91 Z1597 91),Z6072,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2618 u52 52),Z6972,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3784,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1136,(R Z5089 u22 22),Z1136,Z1136⟩,⟨(R u116 Z1847 116),Z6248,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2916 57),Z7142,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4148,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1330,Z5342,Z1330,Z1330⟩,⟨(R u72 Z2047 72),Z6500,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z3143 121),Z7374,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z761,Z4436,Z761,Z761⟩,⟨Z1519,Z5957,Z1519,Z1519⟩,⟨(R u47 Z2402 47),Z6829,(R u47 Z2402 47),(R u47 Z2402 47)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3619,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z935,Z4690,Z935,Z935⟩,⟨(R u128 Z1641 128),Z6113,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2696 116),(R (R Z7014 u55 55) u119 119),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,⟨Z1156,Z5138,Z1156,Z1156⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6302,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2939 121),Z7205,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z628,Z4204,Z628,Z628⟩,⟨(R u27 Z1367 27),(R Z5419 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z6595 u55 55) u119 119),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u110 Z3194 110),Z7435,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z798 u8 8),Z4496,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1539,Z5990,Z1539,Z1539⟩,⟨Z2537,Z6889,Z2537,Z2537⟩⟩,⟨⟨(R u72 Z331 72),Z3660,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1000,Z4917,Z1000,Z1000⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6158,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7060,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5193 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1898 101),(R (R Z6344 u55 55) u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2955 57),Z7254,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z670,(R Z4255 u22 22),Z670,Z670⟩,⟨(R u91 Z1389 91),(R Z5450 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2161 110),Z6723,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u128 Z3294 128),Z7509,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨Z113,Z3525,Z113,Z113⟩,⟨(R u1 Z833 1),Z4568,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1558 27),Z6034,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2574,Z6929,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z391 72),Z3712,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1029,Z5062,Z1029,Z1029⟩,⟨Z1789,Z6198,Z1789,Z1789⟩,⟨Z2805,Z7092,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z554 91),Z4084,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u72 Z1246 72),Z5231,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z1958,Z6450,Z1958,Z1958⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7333,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u110 Z701 110),Z4308,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u91 Z1421 91),(R Z5495 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6753,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,⟨Z3337,Z7640,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R (R Z7739 u55 55) u119 119),(R u65 Z20 65)⟩,⟨(R u47 Z728 47),Z4380,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1498 u85 85),(R Z5644 u124 124),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R u110 Z2381 110) u112 112),Z6795,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩⟩,⟨⟨(R u72 Z174 72),Z3591,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z920,(R Z4659 u112 112),Z920,Z920⟩,⟨Z1608,(R (R Z6095 u55 55) u119 119),Z1608,Z1608⟩,⟨(R u116 Z2674 116),(R (R Z6980 u55 55) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z429,Z3791,Z429,Z429⟩,⟨Z1140,(R (R Z5095 u22 22) u112 112),Z1140,Z1140⟩,⟨Z1851,Z6258,Z1851,Z1851⟩,⟨(R u57 Z2924 57),(R (R Z7170 u55 55) u119 119),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4156,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1348,(R Z5360 u124 124),Z1348,Z1348⟩,⟨(R u57 Z2070 57),Z6536,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3155,Z7401,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3441,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z773 u111 111),Z4448,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1527,Z5964,Z1527,Z1527⟩,⟨(R u47 Z2408 47),Z6839,(R u47 Z2408 47),(R u47 Z2408 47)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3635,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z954 27),Z4704,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,Z6122,Z1646,Z1646⟩,⟨Z2700,Z7041,Z2700,Z2700⟩⟩,⟨⟨Z481,Z3843,Z481,Z481⟩,⟨Z1182,Z5144,Z1182,Z1182⟩,⟨(R u37 Z1883 37),Z6310,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2943 121),Z7227,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4216,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1372 27),(R Z5427 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z6622 u55 55) u119 119),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u128 (R u110 Z3198 110) 128),Z7445,(R u128 (R u110 Z3198 110) 128),(R u128 (R u110 Z3198 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z803 u8 8),Z4516,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1543,Z5997,Z1543,Z1543⟩,⟨Z2558,(R (R Z6899 u55 55) u119 119),Z2558,Z2558⟩⟩,⟨⟨Z352,Z3666,Z352,Z352⟩,⟨(R Z1011 u52 52),(R Z4953 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1735 u38 38),(R (R Z6163 u55 55) u119 119),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2781,Z7070,Z2781,Z2781⟩⟩,⟨⟨Z511,Z3880,Z511,Z511⟩,⟨(R u72 Z1230 72),(R Z5209 u22 22),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1903 101),Z6358,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2978 121),(R (R Z7263 u55 55) u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z674,Z4268,Z674,Z674⟩,⟨(R u91 Z1393 91),(R Z5460 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2188 47),Z6732,(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u128 (R Z3312 u124 124) 128),(R (R Z7520 u55 55) u119 119),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u65 Z859 65),Z4584,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z6046,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2580 116),Z6935,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u72 Z395 72),Z3750,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u116 Z1034 116),Z5072,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1814,Z6222,Z1814,Z1814⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),Z7110,(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z565,Z4108,Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5314 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6458,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨Z3105,(R (R Z7341 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z705,(R Z4320 u22 22),Z705,Z705⟩,⟨(R u91 Z1426 91),(R Z5505 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,Z6761,Z2276,Z2276⟩,⟨Z3343,Z7649,Z3343,Z3343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3401,Z7773,(R u65 Z25 65)⟩,⟨(R u47 Z742 47),(R Z4396 u112 112),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1503,(R Z5839 u112 112),Z1503,Z1503⟩,⟨(R u47 Z2388 47),Z6803,(R u47 Z2388 47),(R u47 Z2388 47)⟩⟩,⟨⟨(R u72 Z180 72),Z3602,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z927,(R Z4672 u112 112),Z927,Z927⟩,⟨(R Z1628 u64 64),Z6104,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2680 116),(R (R Z6990 u55 55) u119 119),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3813,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1144 u85 85),Z5104,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z1855 108),Z6284,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2929 57),Z7185,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4172,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1355,Z5371,Z1355,Z1355⟩,⟨(R u121 Z2096 121),(R (R Z6561 u55 55) u119 119),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7409 u55 55) u119 119),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3447,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z777,Z4464,Z777,Z777⟩,⟨Z1531,Z5970,Z1531,Z1531⟩,⟨(R u57 Z2490 57),Z6848,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z287 72),Z3642,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z971 91),Z4720,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1651 128),Z6130,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7045,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z485,Z3860,Z485,Z485⟩,⟨(R (R Z1198 u85 85) u119 119),Z5163,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z1890 101),Z6318,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2947 57),Z7235,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4228 u112 112),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1380 91),(R (R Z5436 u22 22) u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2150 110),(R (R Z6702 u55 55) u119 119),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨Z3202,Z7458,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z809,Z4532,Z809,Z809⟩,⟨Z1547,Z6017,Z1547,Z1547⟩,⟨(R Z2562 u52 52),Z6909,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u72 Z383 72),Z3690,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1015 u52 52),(R Z4962 u22 22),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1760,Z6178,Z1760,Z1760⟩,⟨Z2792,Z7074,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z520 27),Z3884,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1236,(R Z5214 u22 22),Z1236,Z1236⟩,⟨(R u101 Z1934 101),Z6369,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2982 121),Z7297,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z682,Z4280,Z682,Z682⟩,⟨(R u27 Z1397 27),(R Z5472 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2205 108),Z6737,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u128 (R (R Z3316 u112 112) u124 124) 128),(R (R Z7529 u55 55) u119 119),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z885,(R Z4612 u124 124),Z885,Z885⟩,⟨(R u91 Z1580 91),Z6058,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,(R (R Z6944 u55 55) u119 119),Z2584,Z2584⟩⟩,⟨⟨(R u72 Z399 72),Z3760,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5076,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1819,(R (R Z6226 u55 55) u119 119),Z1819,Z1819⟩,⟨(R u128 Z2899 128),Z7119,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z576,Z4123,Z576,Z576⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5320 u22 22) u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1988 101),Z6464,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z3112 57),(R (R Z7351 u55 55) u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z709,(R Z4336 u22 22),Z709,Z709⟩,⟨(R u21 Z1449 21),Z5521,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z2296 37),Z6768,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3353,(R (R Z7658 u55 55) u119 119),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36793 ok36793)
