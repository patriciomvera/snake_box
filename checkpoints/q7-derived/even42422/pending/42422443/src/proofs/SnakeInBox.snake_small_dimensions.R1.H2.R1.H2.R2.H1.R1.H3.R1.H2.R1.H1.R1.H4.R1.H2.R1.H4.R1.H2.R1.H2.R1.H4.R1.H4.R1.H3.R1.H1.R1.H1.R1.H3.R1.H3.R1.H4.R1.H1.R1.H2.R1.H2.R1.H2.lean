import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s33504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307490654584856) (lf 57349) (lf 57349)) (node (lf 11342766243) (lf 8264916051025648255006) (lf 11342766243) (lf 11342766243)) (node (lf 1695823) (lf 806232304564568090) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 720660609083113498) (lf 2056403) (lf 2056403))) (node (node (lf 106507) (lf 136352865214584) (lf 106507) (lf 106507)) (node (lf 11745419407) (lf 8486529189186280128556) (lf 11745419407) (lf 11745419407)) (node (lf 6376087579) (lf 1062970470351863900) (lf 6376087579) (lf 6376087579)) (node (lf 141304224522429) (lf 9445579732637779984420) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268893321) (lf 139648580960286) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 8265105231896812109908) (lf 12416622745) (lf 12416622745)) (node (lf 15369789603) (lf 8707601867903835865096) (lf 15369789603) (lf 15369789603)) (lf 3227907)) (node (node (lf 87421577519247) (lf 6346382606463792283672) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 1112492471180820488) (lf 4362592287) (lf 4362592287)) (node (lf 13429788193594314408036) (lf 8117450174931155845132) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211))) (node (node (node (lf 1597603) (lf 878296496611885096) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 8486276985408123666472) (lf 12416524453) (lf 12416524453)) (node (lf 16107815112) (lf 882803943993278496) (lf 16107815112) (lf 16107815112)) (node (lf 16443547861) (lf 8117450182627737239578) (lf 16443547861) (lf 16443547861))) (node (node (lf 9961593105863866925062) (lf 1026943873429831776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105564794618024) (lf 9298023803242437673012) (lf 105564794618024) (lf 105564794618024)) (node (lf 12839492374438441861148) (lf 1071986461673111660) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153061709118619886) (lf 8117450201319434911804) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845873339) (lf 9150666042126304673878) (lf 16845873339) (lf 16845873339)) (node (lf 1099008066820260036) (lf 8781641045777941495816) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326221)) (node (node (lf 88521357631641) (lf 8265105198911463276568) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567457) (lf 806222408020246540) (lf 70922862567457) (lf 70922862567457)) (node (lf 1957999) (lf 6051225688587089690638) (lf 1957999) (lf 1957999)) (lf 3277151))) (node (node (node (lf 1351813) (lf 1080971124630487086) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 8486466136592473571368) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832804051) (lf 1112510065246175268) (lf 14832804051) (lf 14832804051)) (node (lf 140754200477940) (lf 7231862355198526914592) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12147990675) (lf 1135039060579942512) (lf 12147990675) (lf 12147990675)) (node (lf 93091568025198314593337380) (lf 9150593972437638709312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690034719) (lf 9445363544462503018504) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926889590897) (lf 8707854102468317904964) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10478020867438799962124) (lf 16644636792) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723839311925) (lf 8855473108646722584676) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040425) (lf 8781289767206029213708) (lf 6913040425) (lf 6913040425)) (lf 3178789)) (node (node (lf 1351843) (lf 8412471988117571960860) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 98415686696972) (lf 1614019) (lf 1614019)) (node (lf 9372026984762366017742) (lf 6936714440123032567822) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3391859))) (node (node (node (lf 9740061028098481635332) (lf 1116999922454822970) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12684992653) (lf 9297969755648862617644) (lf 12684992653) (lf 12684992653)) (node (lf 8120885333) (lf 1112519962461585468) (lf 8120885333) (lf 8120885333)) (node (lf 16846250171) (lf 9445615759235775758368) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838725143) (lf 116558702215196) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 1117010368754810966) (lf 1466535) (lf 1466535)) (node (lf 6510338081) (lf 693629115714191368) (lf 6510338081) (lf 6510338081)) (node (lf 141304358904001) (lf 1153051255569743966) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 121508719763613) (lf 138553498501216) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138605) (lf 9372081028500401651824) (lf 106115557138605) (lf 106115557138605)) (node (lf 8255283307) (lf 8707583855704349605900) (lf 8255283307) (lf 8255283307)) (lf 3350935)) (node (node (lf 125906229436579) (lf 9371909845535072895004) (lf 125906229436579) (lf 125906229436579)) (node (lf 179227241136206) (lf 1112479277443743758) (lf 179227241136206) (lf 179227241136206)) (node (lf 1974511) (lf 8781532962685419290638) (lf 1974511) (lf 1974511)) (lf 13087604776)))) (node (node (node (node (lf 286727) (lf 1026927927625547800) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 1080973872335814686) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 1112496870435356698) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 6936714446720102334490) (lf 1728691) (lf 1728691))) (node (node (lf 1206980094170578948) (lf 1008922877850550356) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040452239) (lf 9150620983040286703660) (lf 16040452239) (lf 16040452239)) (node (lf 14698569883) (lf 1112519964609069148) (lf 14698569883) (lf 14698569883)) (node (lf 139104127525053) (lf 8781532974780047196196) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416393353) (lf 126455112319016) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 9150593983432754987092) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 8117414143935113560072) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 855771900802187414) (lf 8486258962213521129496) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341855) (lf 1112510063367127048) (lf 8523341855) (lf 8523341855)) (node (lf 13429788193594314358828) (lf 9445615748240659480588) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3162451))) (node (node (node (lf 2483101701) (lf 1026927928699289640) (lf 2483101701) (lf 2483101701)) (node (lf 828755251310133384) (lf 7084360464600666636328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12470404365078758055954) (lf 98417028874272) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 991351) (lf 9445615755937240875034) (lf 991351) (lf 991351))) (node (node (lf 95668115988614) (lf 1135030264486920288) (lf 95668115988614) (lf 95668115988614)) (node (lf 131954281660584) (lf 9298023806540972556346) (lf 131954281660584) (lf 131954281660584)) (node (lf 139103322218715) (lf 1153052358504087662) (lf 139103322218715) (lf 139103322218715)) (node (lf 1148555360443678910) (lf 9445615774628938547260) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 981886983952621714) (lf 123158187999296) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 8855464099248444571744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 1152996279988240392) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260687)) (node (node (lf 123705863954585) (lf 8486511163792654336024) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744829) (lf 1112473779751305228) (lf 141300197744829) (lf 141300197744829)) (node (lf 69826572574767) (lf 693632414249074702) (lf 69826572574767) (lf 69826572574767)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 963877534721294388) (lf 1006706695) (lf 1006706695)) (node (lf 1417381) (lf 8855464068462118993960) (lf 1417381) (lf 1417381)) (node (lf 16443482325) (lf 1071946878650048548) (lf 16443482325) (lf 16443482325)) (node (lf 140754200477880) (lf 8781388857392947822624) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12147957893) (lf 1144052856904466556) (lf 12147957893) (lf 12147957893)) (node (lf 12416622757) (lf 9150620994035402981440) (lf 12416622757) (lf 12416622757)) (node (lf 69825364451359) (lf 6936615357632695353352) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889525313) (lf 1071964470836445252) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 103914654638235) (lf 125358553464916) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570810925) (lf 9150666049822886068324) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121098341) (lf 6936669403027247153164) (lf 8121098341) (lf 8121098341)) (lf 3359031)) (node (node (lf 1859747) (lf 8412490002516081475612) (lf 1859747) (lf 1859747)) (node (lf 178127595274309) (lf 1071933684510515212) (lf 178127595274309) (lf 178127595274309)) (node (lf 9372026984762097385646) (lf 8707601871202370748430) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3449251))) (node (node (node (lf 1188972293469052934) (lf 1008913531800387648) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130303739076749) (lf 8412580083304722071596) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885273) (lf 1153057306910392380) (lf 8120885273) (lf 8120885273)) (node (lf 70926889607277) (lf 9445723845626832846880) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14429659287) (lf 126454307012636) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 1135030264822464608) (lf 2023615) (lf 2023615)) (node (lf 70925010313249) (lf 6051252706886319079432) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751809)) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 806221308240166920) (lf 103915996946589) (lf 103915996946589)) (node (lf 16846266603) (lf 7231862344203410636812) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 125905424130181) (lf 9298167905236374257692) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490495625) (lf 882783600276701198) (lf 13490495625) (lf 13490495625)) (node (lf 2105585) (lf 8781641049076476379150) (lf 2105585) (lf 2105585)) (lf 1638595)))) (node (node (node (node (lf 1204357) (lf 878307490923020316) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 9371909846634584522782) (lf 15503515783) (lf 15503515783)) (node (lf 1695887) (lf 1062934181702950938) (lf 1695887) (lf 1695887)) (node (lf 8389566517) (lf 8781388854094412939290) (lf 8389566517) (lf 8389566517))) (node (node (lf 94568470126724) (lf 1008923970718318603) (lf 94568470126724) (lf 94568470126724)) (node (lf 16174669997) (lf 9372026947921477763116) (lf 16174669997) (lf 16174669997)) (node (lf 53332555816989) (lf 135805524607070) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513899808129212) (lf 8781641061171104284708) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 32437673631771) (lf 116559775957036) (lf 32437673631771) (lf 32437673631771)) (node (lf 9150449853405299277976) (lf 8855446079352376918102) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162274341) (lf 9445579717244617195528) (lf 59930162274341) (lf 59930162274341)) (lf 3260681)) (node (node (lf 1318945) (lf 1008916277895102488) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 1112518859460280328) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091621) (lf 9445723834631716569100) (lf 139104396091621) (lf 139104396091621)) (lf 3195229))) (node (node (node (lf 4630814725) (lf 1135014319756378152) (lf 4630814725) (lf 4630814725)) (node (lf 15772115119) (lf 8265006128515753967656) (lf 15772115119) (lf 15772115119)) (node (lf 14430134419) (lf 1071944679626792992) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 9445723842328297963546) (lf 2040055) (lf 2040055))) (node (node (lf 1237139) (lf 1117018065000661092) (lf 1237139) (lf 1237139)) (node (lf 483379) (lf 9298239979323086733370) (lf 483379) (lf 483379)) (node (lf 139103322218653) (lf 5903588682303826657288) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841377) (lf 9445723861019995635772) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 51129505521691) (lf 136352327729216) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026781) (lf 9150621011627589025888) (lf 35738222026781) (lf 35738222026781)) (node (lf 843815) (lf 5682236762817187397644) (lf 843815) (lf 843815)) (lf 3195163)) (node (node (lf 123708011454621) (lf 9150666008041444212760) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 806234502648332300) (lf 106115557171361) (lf 106115557171361)) (node (lf 110621361578709332567834702) (lf 6051252710184853962766) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3244397))) (node (node (node (lf 319495) (lf 1116999922052169780) (lf 319495) (lf 319495)) (node (lf 12684992677) (lf 9298194933431208296488) (lf 12684992677) (lf 12684992677)) (node (lf 712787) (lf 882808893070671932) (lf 712787) (lf 712787)) (node (lf 8389615675) (lf 846764697184600096) (lf 8389615675) (lf 8389615675))) (node (node (lf 810733705035399300) (lf 125354526933016) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9002857885867424759972) (lf 9298276011418640646208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424664121374) (lf 8707502788712033533960) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926620958785) (lf 9445804930211334963268) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 14832345243) (lf 126458199326806) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187765) (lf 9372081021903331885156) (lf 106115557187765) (lf 106115557187765)) (node (lf 1621361844068073572) (lf 8707556834106585333772) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3522871)) (node (node (lf 55528894308389) (lf 9150422815860589019164) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 1153057303689166860) (lf 125908377215173) (lf 125908377215173)) (node (lf 70926084202605) (lf 8117414147233648443406) (lf 70926084202605) (lf 70926084202605)) (lf 3416479))) (node (node (node (lf 92919001325701) (lf 1116999922857476160) (lf 92919001325701) (lf 92919001325701)) (node (lf 1564847) (lf 1080973873275338796) (lf 1564847) (lf 1564847)) (node (lf 8120967193) (lf 1062957276212330564) (lf 8120967193) (lf 8120967193)) (node (lf 68726792364093) (lf 8781713116566119088160) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429708439) (lf 13423067166) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 1117018065336205412) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 141302345474209) (lf 720650713478463496) (lf 141302345474209) (lf 141302345474209)) (lf 141303956250817)) (node (node (lf 52228882915343) (lf 138553901154406) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 806229004821676040) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1958123) (lf 8781388846397831544844) (lf 1958123) (lf 1958123)) (lf 3342661)) (node (node (lf 8412526040113757855906) (lf 9150611967044938924060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1486246157188972554) (lf 98415820914702) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2007267) (lf 1152999578523123726) (lf 2007267) (lf 2007267)) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 878307491057238046) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 8855473070163815612446) (lf 2751766537) (lf 2751766537)) (node (lf 16175079631) (lf 1153019921233346586) (lf 16175079631) (lf 16175079631)) (node (lf 16712114357) (lf 846761398649716762) (lf 16712114357) (lf 16712114357))) (node (node (lf 94568470126724) (lf 1080981565829988363) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953428137) (lf 7084387492795500675124) (lf 12953428137) (lf 12953428137)) (node (lf 68725987057693) (lf 140749501890654) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023726687) (lf 1153011673151029284) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 85232590957988797898440714) (lf 131952938975276) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819341499) (lf 9150611998930776129622) (lf 12819341499) (lf 12819341499)) (node (lf 134706081079493) (lf 8781532959386884407304) (lf 134706081079493) (lf 134706081079493)) (lf 3195149)) (node (node (lf 35736342732825) (lf 1144024266716463128) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 1112519958971924488) (lf 12819226783) (lf 12819226783)) (node (lf 1080994218402152620) (lf 8781713105571002810380) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342685))) (node (node (node (lf 13221568645) (lf 1026927928967725100) (lf 13221568645) (lf 13221568645)) (node (lf 128655344124076) (lf 1026930677478359080) (lf 128655344124076) (lf 128655344124076)) (node (lf 6241820755) (lf 846775147242684452) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 8781713113267584204826) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1080990367493259366) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 8265105220901695832128) (lf 1532083) (lf 1532083)) (node (lf 1135030266232520860) (lf 8117197971152999383048) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70927023808577) (lf 8781713131959281877052) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 33537319477261) (lf 15034024032) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 9372026976508780085344) (lf 33539064438813) (lf 33539064438813)) (node (lf 135255904018598) (lf 7231763265011608305676) (lf 135255904018598) (lf 135255904018598)) (lf 3490077)) (node (node (lf 1008911880453079196) (lf 9297870667660967264284) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953526433) (lf 882803942651101196) (lf 12953526433) (lf 12953526433)) (node (lf 140203907735783) (lf 720654012013346830) (lf 140203907735783) (lf 140203907735783)) (lf 3244399))) (node (node (node (lf 10134610055) (lf 109964250529850) (lf 10134610055) (lf 10134610055)) (node (lf 15906349229) (lf 9372080988917983051816) (lf 15906349229) (lf 15906349229)) (node (lf 135254360342678) (lf 1062952878165819452) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980598971) (lf 8117450185926272122912) (lf 16980598971) (lf 16980598971))) (node (node (lf 954862087519223940) (lf 86871887822876) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1515687) (lf 1144030867007455316) (lf 1515687) (lf 1515687)) (node (lf 6510338141) (lf 6051225685288554807304) (lf 6510338141) (lf 6510338141)) (node (lf 141304359002361) (lf 8781713149551467921500) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12684894365) (lf 125359358771296) (lf 12684894365) (lf 12684894365)) (node (lf 103916399665309) (lf 9298276032309361573990) (lf 103916399665309) (lf 103916399665309)) (node (lf 1621361844068057128) (lf 6936696424625011425292) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3178813)) (node (node (lf 88255274414894044227608580) (lf 1035937875927810076) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 954873085387358340) (lf 720654009127665678) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175194349) (lf 9445579720543152078862) (lf 16175194349) (lf 16175194349)) (lf 3277185))) (node (node (node (lf 900803497552822404) (lf 117661167542358) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452263) (lf 8486511174787770613804) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956256280) (lf 1153029268759904324) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139105067180221) (lf 8117414159328276348964) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1677910025) (lf 125354929586206) (lf 1677910025) (lf 1677910025)) (node (lf 3825541145) (lf 1117024662405972080) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 6936714436824497684488) (lf 6913040483) (lf 6913040483)) (lf 9482770504547611443392)) (node (node (lf 88521357615247) (lf 139654083887216) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298010295745849426076) (lf 738665109102297096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930667) (lf 846753702068322316) (lf 68727060930667) (lf 68727060930667)) (lf 3260743)) (node (node (lf 8412526040113757855876) (lf 9298275991627431346204) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 1071934784022142990) (lf 1794243) (lf 1794243)) (node (lf 2023651) (lf 6051252716781923729434) (lf 2023651) (lf 2023651)) (lf 16107724912))))) (node (node (node (node (node (lf 155653) (lf 109964250251288) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 9371720695450234617886) (lf 11745435815) (lf 11745435815)) (node (lf 778319) (lf 1112477079225761818) (lf 778319) (lf 778319)) (node (lf 2056371) (lf 8707583863400931000346) (lf 2056371) (lf 2056371))) (node (node (lf 122891) (lf 138551888470140) (lf 122891) (lf 122891)) (node (lf 16040452263) (lf 9150611975841031946284) (lf 16040452263) (lf 16040452263)) (node (lf 14832853203) (lf 1112518865097424988) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 8117450188125295378468) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88520954929289) (lf 94569274638376) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 9150548947436481200212) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 8781388844198808289288) (lf 15772475619) (lf 15772475619)) (lf 3252619)) (node (node (lf 105014032031887) (lf 6420169582758764707864) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 882803942382665736) (lf 4228341807) (lf 4228341807)) (node (lf 13429734148749317144620) (lf 882782499087351820) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244363))) (node (node (node (lf 873787397950718084) (lf 878307491728326696) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342749833) (lf 9150359772062875484200) (lf 11342749833) (lf 11342749833)) (node (lf 16107962574) (lf 1112496870838009888) (lf 16107962574) (lf 16107962574)) (node (lf 16443547829) (lf 882790195668746266) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961593105864873598986) (lf 1035951072684589152) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1080969475363537064) (lf 8855473082258443518004) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 12839492372788973043740) (lf 1112519965682810988) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099734106302) (lf 882808887366418492) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981871590655615122) (lf 105565599039546) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001394393243) (lf 9372026971011221946454) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008066820260004) (lf 9445723832432693313544) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162383)) (node (node (lf 106113677910173) (lf 8486466127796380549144) (lf 106113677910173) (lf 106113677910173)) (node (lf 11806208975238779568160) (lf 639588120886624268) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 69826572574827) (lf 6936669404126758780942) (lf 69826572574827) (lf 69826572574827)) (lf 3318163))) (node (node (node (lf 1613957) (lf 1116999921649516590) (lf 1613957) (lf 1613957)) (node (lf 59927477723173) (lf 9150548923247225389096) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916741) (lf 135800692654116) (lf 14295916741) (lf 14295916741)) (node (lf 1153058410315284664) (lf 8117306070738196004896) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295670931) (lf 1144046259834699888) (lf 14295670931) (lf 14295670931)) (node (lf 11363716799950966136882) (lf 9298167925027583557696) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825498701911) (lf 5682236760618164142088) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590881) (lf 8781641078763290329156) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10478164998020239958042) (lf 16913072252) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738221912093) (lf 9150621013826612281444) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121098343) (lf 9445372553860781031436) (lf 8121098343) (lf 8121098343)) (lf 3227941)) (node (node (lf 15235063971) (lf 8486258964412544385052) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 135799082041356) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017710) (lf 7231862345302922264590) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3424627))) (node (node (node (lf 1188963496369373188) (lf 1144021520219095098) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15906349229) (lf 7084387488397454164012) (lf 15906349229) (lf 15906349229)) (node (lf 5839167513) (lf 1153024867290284083) (lf 5839167513) (lf 5839167513)) (node (lf 16846119099) (lf 990879885260718112) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 117658213859356) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 1144031966519083094) (lf 1466519) (lf 1466519)) (node (lf 70925010329633) (lf 8707556831907562078216) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358772929) (lf 1153052355081388126) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14832345229) (lf 139653010145376) (lf 14832345229) (lf 14832345229)) (node (lf 106115557138589) (lf 9372081032898448162936) (lf 106115557138589) (lf 106115557138589)) (node (lf 13355992209000642732130) (lf 8781370831999322030092) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3375425)) (node (node (lf 99517413531813) (lf 8412724189696705167388) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328774) (lf 1112492471583473678) (lf 179226167328774) (lf 179226167328774)) (node (lf 17248952557) (lf 9445615749340171108366) (lf 17248952557) (lf 17248952557)) (lf 13087637548)))) (node (node (node (node (lf 286739) (lf 1035935126880305176) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 8412670147600688250910) (lf 15503515811) (lf 15503515811)) (node (lf 6375989263) (lf 990890334647713818) (lf 6375989263) (lf 6375989263)) (node (lf 9224480056518695862450) (lf 7231862351899992031258) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1206988890263601156) (lf 1026937276360065108) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403384938639) (lf 9298194935630231552044) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846119067) (lf 1153042462899437660) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345131228) (lf 9445615761434799013924) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101715631349897) (lf 131952670539816) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 9298185950421209350228) (lf 12416524441) (lf 12416524441)) (node (lf 7315693637) (lf 846751503045066760) (lf 7315693637) (lf 7315693637)) (lf 3178761)) (node (node (lf 855771900802187406) (lf 8855193843688383250456) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953575611) (lf 98415418261512) (lf 12953575611) (lf 12953575611)) (node (lf 132507057873125) (lf 990868890144440332) (lf 132507057873125) (lf 132507057873125)) (lf 3227993))) (node (node (node (lf 4630585349) (lf 1035935127954047016) (lf 4630585349) (lf 4630585349)) (node (lf 12550791341) (lf 9297969753449839362088) (lf 12550791341) (lf 12550791341)) (node (lf 14430150867) (lf 135800424218656) (lf 14430150867) (lf 14430150867)) (node (lf 1040503) (lf 990876586725834778) (lf 1040503) (lf 1040503))) (node (node (lf 113260302033030) (lf 1144037463741677664) (lf 113260302033030) (lf 113260302033030)) (node (lf 131954281644200) (lf 8412670162993851039802) (lf 131954281644200) (lf 131954281644200)) (node (lf 123709890977949) (lf 1153057310265835630) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 990895278423507004) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 9150612004428334268512) (lf 1548349) (lf 1548349)) (node (lf 1099008066820014244) (lf 8781713103371979554824) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3293455)) (node (node (lf 123708011454623) (lf 9150593950447406153752) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575585) (lf 720652909616037900) (lf 12953575585) (lf 12953575585)) (node (lf 69826438324327) (lf 8707556835206096961550) (lf 69826438324327) (lf 69826438324327)) (lf 3457387))) (node (node (node (lf 73735) (lf 1008913530995081268) (lf 73735) (lf 73735)) (node (lf 1548461) (lf 9150611973642008690728) (lf 1548461) (lf 1548461)) (node (lf 16443416773) (lf 1071955128611618852) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 9445471644047699640352) (lf 2056315) (lf 2056315))) (node (node (lf 14295441541) (lf 13423018008) (lf 14295441541) (lf 14295441541)) (node (lf 12685058213) (lf 9150666030031676768320) (lf 12685058213) (lf 12685058213)) (node (lf 69825364418591) (lf 7231763262812585050120) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889394241) (lf 1153029265337073732) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 121506840682651) (lf 131955623329876) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570745373) (lf 9298240002412830916708) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584129065) (lf 7231817308207136849932) (lf 7584129065) (lf 7584129065)) (lf 3408183)) (node (node (lf 1351717) (lf 8486276978811053899804) (lf 1351717) (lf 1351717)) (node (lf 178126521409540) (lf 1071955127001006092) (lf 178126521409540) (lf 178126521409540)) (node (lf 9372022478413690945710) (lf 8781388847497343172622) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3187075))) (node (node (node (lf 1188972293469052932) (lf 1026927930309902400) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 130304812884109) (lf 9298023798844391161900) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967253) (lf 990899682174271556) (lf 8120967253) (lf 8120967253)) (node (lf 70926889492573) (lf 1062937480238186528) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671546515) (lf 136349911810076) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 1144037464077221984) (lf 1368215) (lf 1368215)) (node (lf 8657838113) (lf 6936696422425988169736) (lf 8657838113) (lf 8657838113)) (lf 141304224686305)) (node (node (lf 18144022454287) (lf 139653278580836) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971885) (lf 1112466082901360648) (lf 139100905971885) (lf 139100905971885)) (node (lf 1941739) (lf 8117306059743079727116) (lf 1941739) (lf 1941739)) (lf 3227973)) (node (node (lf 125906229502117) (lf 9371954881531346681884) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490487432) (lf 1112496869630050318) (lf 13490487432) (lf 13490487432)) (node (lf 111830139851395718072385586) (lf 9445723835731228196878) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 1008913529384468508) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 8855446048566051340318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714383) (lf 1062947928685772826) (lf 16040714383) (lf 16040714383)) (node (lf 16980582645) (lf 9445471640749164757018) (lf 16980582645) (lf 16980582645))) (node (node (lf 10470137988) (lf 1008923977362178134) (lf 10470137988) (lf 10470137988)) (node (lf 12953444521) (lf 9298276000423524368428) (lf 12953444521) (lf 12953444521)) (node (lf 68725718605853) (lf 130849266450483) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 9445723847825856102436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 50029859676187) (lf 123156845821996) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 9150593984532266614870) (lf 1531963) (lf 1531963)) (node (lf 130307497681093) (lf 8117450172732132589576) (lf 130307497681093) (lf 130307497681093)) (lf 3293449)) (node (node (lf 18144022470681) (lf 1035937875659374616) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325103) (lf 1071931485487259656) (lf 12819325103) (lf 12819325103)) (node (lf 132507057823917) (lf 1062926485121908748) (lf 132507057823917) (lf 132507057823917)) (lf 3244381))) (node (node (node (lf 9463472261) (lf 1144021519011135528) (lf 9463472261) (lf 9463472261)) (node (lf 15772115107) (lf 9150449844055423057960) (lf 15772115107) (lf 15772115107)) (node (lf 14698569875) (lf 1071955128343183392) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 1062934181703303194) (lf 2089207) (lf 2089207))) (node (node (lf 1269907) (lf 1135032463510175844) (lf 1269907) (lf 1269907)) (node (lf 417827) (lf 1008916280579457088) (lf 417827) (lf 417827)) (node (lf 139103053717661) (lf 6051162634893771505672) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841345) (lf 1062952873400975420) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 33537051025421) (lf 138551351017536) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 9298194964217533874272) (lf 68723839311931) (lf 68723839311931)) (node (lf 135255904018658) (lf 5903597691702104670220) (lf 135255904018658) (lf 135255904018658)) (lf 3244315)) (node (node (lf 123708011454617) (lf 7895918118056491204636) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953559201) (lf 1112479277309526028) (lf 12953559201) (lf 12953559201)) (node (lf 110620845065368920025317422) (lf 6936696425724523053070) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260781))) (node (node (node (lf 9597689991) (lf 1135014320561684532) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 9371981909726180720680) (lf 11611185293) (lf 11611185293)) (node (lf 778327) (lf 1112510066856788028) (lf 778327) (lf 778327)) (node (lf 17114833147) (lf 8707709967489032486944) (lf 17114833147) (lf 17114833147))) (node (node (lf 954848893111255172) (lf 131951596797976) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 93696104730989123072213014) (lf 9372062987713613070400) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424395685918) (lf 8781289765007005958152) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926084087873) (lf 1062970465587019868) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 121506572230797) (lf 131955757547606) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187741) (lf 9150666050922397696102) (lf 106115557187741) (lf 106115557187741)) (node (lf 1621357445350457384) (lf 8781343810401557757964) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3359035)) (node (node (lf 55528894341157) (lf 8855301932278463594524) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 693632411363393550) (lf 117111478853765) (lf 117111478853765)) (node (lf 8657969263) (lf 846754801579950094) (lf 8657969263) (lf 8657969263)) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 1135014321366990912) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433743) (lf 1117002670294368300) (lf 1433743) (lf 1433743)) (node (lf 1549304248956272724) (lf 1071964470836232243) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852675792889672658288700) (lf 9445795903220870905888) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 116558836432926) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 1080990367828803686) (lf 4362543157) (lf 4362543157)) (node (lf 17248821409) (lf 8707583853505326350344) (lf 17248821409) (lf 17248821409)) (lf 141303956119745)) (node (node (lf 52228882882575) (lf 139653412798566) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401697964) (lf 1112473779482869768) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1925347) (lf 9445471633052583362572) (lf 1925347) (lf 1925347)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 9298185919634883772444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 135799216259086) (lf 1695939) (lf 1695939)) (node (lf 2007251) (lf 8781713106670514438158) (lf 2007251) (lf 2007251)) (lf 15302418532)))) (node (node (node (node (lf 1597575) (lf 1080971123556745246) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 9150666011339979096094) (lf 11342766245) (lf 11342766245)) (node (lf 16175079625) (lf 1153057304628690970) (lf 16175079625) (lf 16175079625)) (node (lf 16980549861) (lf 8707709964190497603610) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 1080981571400237142) (lf 1171471) (lf 1171471)) (node (lf 16174653609) (lf 8855274923874838855732) (lf 16174653609) (lf 16174653609)) (node (lf 68725718556701) (lf 140754065293406) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634747966) (lf 8781713118765142343716) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85232590957989897410068490) (lf 136350985551916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559963) (lf 8855473100950141190230) (lf 105016045559963) (lf 105016045559963)) (node (lf 134706081079461) (lf 9445615746041636225032) (lf 134706081079461) (lf 134706081079461)) (lf 3244301)) (node (node (lf 53328528777241) (lf 7896161310237346398232) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 1153019920025387016) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399415980) (lf 9445795892225754628108) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162463))) (node (node (node (lf 1155205) (lf 1080971124496269356) (lf 1155205) (lf 1155205)) (node (lf 128655344107682) (lf 1035937876733116456) (lf 128655344107682) (lf 128655344107682)) (node (lf 6241820741) (lf 1112492473059868708) (lf 6241820741) (lf 6241820741)) (node (lf 991349) (lf 9445795899922336022554) (lf 991349) (lf 991349))) (node (node (lf 10537345171) (lf 1117019164512288870) (lf 10537345171) (lf 10537345171)) (node (lf 1466531) (lf 9150548936441364922432) (lf 1466531) (lf 1466531)) (node (lf 1135028616763703452) (lf 630578720930889736) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023743073) (lf 9445795918614033694780) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 51129505521677) (lf 15302459492) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 9298276029010826690656) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108016365720846502) (lf 8117206980551277395980) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178785)) (node (node (lf 1008911880453079192) (lf 9371657643955939688476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17248559289) (lf 1112496869495832588) (lf 17248559289) (lf 17248559289)) (node (lf 132507192058031) (lf 8707583856803861233678) (lf 132507192058031) (lf 132507192058031)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 1008913531397734458) (lf 11208351879) (lf 11208351879)) (node (lf 15906218125) (lf 8412499018511429255212) (lf 15906218125) (lf 15906218125)) (node (lf 135254360342678) (lf 1112518862949941308) (lf 135254360342678) (lf 135254360342678)) (node (lf 17114816747) (lf 882793494203629600) (lf 17114816747) (lf 17114816747))) (node (node (lf 954862087519273092) (lf 94568469331996) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1515671) (lf 1008923977697722454) (lf 1515671) (lf 1515671)) (node (lf 70925010329693) (lf 6936669400828223897608) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002337) (lf 9445795936206219739228) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14832378013) (lf 126458870415456) (lf 14832378013) (lf 14832378013)) (node (lf 139100906021045) (lf 9372063008604333998182) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925227) (lf 7231844329804901122060) (lf 1925227) (lf 1925227)) (lf 3244349)) (node (node (lf 99517145063587) (lf 1117002669220626460) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026930679425286276) (lf 720654013691068430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194349) (lf 8117450176030667472910) (lf 16175194349) (lf 16175194349)) (lf 3309953))) (node (node (node (lf 900812293645844612) (lf 125357748936804) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819226767) (lf 8855446056262632734764) (lf 12819226767) (lf 12819226767)) (node (lf 1794139) (lf 1153057307447263300) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 846766896207855652) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214797321) (lf 131951999451166) (lf 2214797321) (lf 2214797321)) (node (lf 8120639513) (lf 1144046260170244208) (lf 8120639513) (lf 8120639513)) (node (lf 7181492323) (lf 7231862342004387381256) (lf 7181492323) (lf 7181492323)) (lf 9482761497348356702400)) (node (node (lf 105014166282395) (lf 138555109113976) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 806234502379896840) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68726792478765) (lf 8707709956493916209164) (lf 68726792478765) (lf 68726792478765)) (lf 3293511)) (node (node (lf 3154452519) (lf 9372062967922403770396) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 1071955127135223822) (lf 1925315) (lf 1925315)) (node (lf 2023635) (lf 6936696432321592819738) (lf 2023635) (lf 2023635)) (lf 16644595832))))) (node (node (node (node (node (lf 90119) (lf 954870333587488792) (lf 90119) (lf 90119)) (node (lf 11342766215) (lf 1008916278297755678) (lf 11342766215) (lf 11342766215)) (node (lf 909391) (lf 806234503587856410) (lf 909391) (lf 909391)) (node (lf 1859795) (lf 8781370839695903424538) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 139651400097918) (lf 221195) (lf 221195)) (node (lf 12819226767) (lf 9371972904725949218860) (lf 12819226767) (lf 12819226767)) (node (lf 16846135515) (lf 1071977664975962163) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527037) (lf 882795693226885156) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805780617) (lf 13423149096) (lf 10805780617) (lf 10805780617)) (node (lf 12953526441) (lf 8412724220483030745172) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 9445471630853560107016) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 7010483411371519295630) (lf 8855139800492854706200) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 1112496869227397128) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314407980) (lf 8707745985290935238668) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293515))) (node (node (node (lf 1089541) (lf 109964250382376) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 9371720700947792756776) (lf 101716168319113) (lf 101716168319113)) (node (lf 16107962568) (lf 990890335050367008) (lf 16107962568) (lf 16107962568)) (node (lf 16443416757) (lf 8707745992987516633114) (lf 16443416757) (lf 16443416757))) (node (node (lf 81605370723245044522893318) (lf 1080987068958376032) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131953073684648) (lf 9298239976024551850036) (lf 131953073684648) (lf 131953073684648)) (node (lf 12839492374438441811996) (lf 1153051258992459884) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153061709118619838) (lf 8707746011679214305340) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 981886983952629915) (lf 125356808634426) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 9372062999808240975958) (lf 12819325083) (lf 12819325083)) (node (lf 1062975421309026468) (lf 1062924286098653192) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211535)) (node (node (lf 123705863954589) (lf 9150548914451132366872) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575613) (lf 1112467182681440268) (lf 12953575613) (lf 12953575613)) (node (lf 69826572574823) (lf 7231817309306648477710) (lf 69826572574823) (lf 69826572574823)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 1135014320159031342) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 9298167911833444024360) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206597) (lf 1062947929356861476) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 738678306127511584) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537345157) (lf 1135043458626453624) (lf 10537345157) (lf 10537345157)) (node (lf 103916265447589) (lf 9371954901322555981888) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001951) (lf 5903597689503081414664) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590849) (lf 9445723865418042146884) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10805813403) (lf 17047289982) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311917) (lf 9298194966416557129828) (lf 68723839311917) (lf 68723839311917)) (node (lf 7584145449) (lf 5903651734897633214476) (lf 7584145449) (lf 7584145449)) (lf 3309861)) (node (node (lf 1368227) (lf 9150341751067296202780) (lf 1368227) (lf 1368227)) (node (lf 1859779) (lf 1062947927746248716) (lf 1859779) (lf 1859779)) (node (lf 8855513644349823500462) (lf 8117306060842591354894) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539315))) (node (node (node (lf 1188972292462395396) (lf 109964250579008) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15906218125) (lf 9150422824656682041388) (lf 15906218125) (lf 15906218125)) (node (lf 8120967255) (lf 1153024870713393212) (lf 8120967255) (lf 8120967255)) (node (lf 9372081034554964132026) (lf 8707854082677108604960) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671562903) (lf 123155772080156) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 1035951073020133472) (lf 1564839) (lf 1564839)) (node (lf 8657838173) (lf 8781343808202534502408) (lf 8657838173) (lf 8657838173)) (node (lf 141304224751857) (lf 9445804952201567518828) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 14832607389) (lf 126459138850916) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472885) (lf 135798813253640) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040960235) (lf 9445453618654073847820) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 125905692598437) (lf 8855446047466539712540) (lf 125905692598437) (lf 125905692598437)) (node (lf 179227241070598) (lf 882783596854009870) (lf 179227241070598) (lf 179227241070598)) (node (lf 17248952557) (lf 990869989656068110) (lf 17248952557) (lf 17248952557)) (lf 13087801408)))) (node (node (node (node (lf 9518673074317735018500) (lf 1080971123154092056) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11745419399) (lf 8486466131094915432478) (lf 11745419399) (lf 11745419399)) (node (lf 7449731087) (lf 1112510064575086618) (lf 7449731087) (lf 7449731087)) (node (lf 8389599349) (lf 738675007592628250) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206988891270258698) (lf 1080980471888609364) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131404458745999) (lf 9371981911925203976236) (lf 131404458745999) (lf 131404458745999)) (node (lf 1126020867820241050) (lf 1153057309057876060) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345131196) (lf 990882084283973668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828750302635278472) (lf 136350717116456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622825) (lf 8412724221582542372950) (lf 16711622825) (lf 16711622825)) (node (lf 7315693605) (lf 8707709954294892953608) (lf 7315693605) (lf 7315693605)) (lf 3211529)) (node (node (lf 855771900802154638) (lf 9150341748868272947224) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12953575599) (lf 135798813605896) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091627) (lf 8707854071681992327180) (lf 139104396091627) (lf 139104396091627)) (lf 3277145))) (node (node (node (lf 2483134469) (lf 1080971124227833896) (lf 2483134469) (lf 2483134469)) (node (lf 15772115117) (lf 7084387486198430908456) (lf 15772115117) (lf 15772115117)) (node (lf 14698586323) (lf 1062947929088426016) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 8707854079378573721626) (lf 974951) (lf 974951))) (node (node (lf 113261375774854) (lf 1035953271707844708) (lf 113261375774854) (lf 113261375774854)) (node (lf 1466419) (lf 8486529196882861523002) (lf 1466419) (lf 1466419)) (node (lf 139103322218709) (lf 5239505895649074839560) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841401) (lf 8707854098070271393852) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18143888236557) (lf 126456722931776) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026805) (lf 9298185957018279116896) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 9445795890026731372552) (lf 1892455) (lf 1892455)) (lf 3326223)) (node (node (lf 106113677893785) (lf 8855473066865280729112) (lf 106113677893785) (lf 106113677893785)) (node (lf 17248559295) (lf 806232303625043980) (lf 17248559295) (lf 17248559295)) (node (lf 69826438324271) (lf 8781343811501069385742) (lf 69826438324271) (lf 69826438324271)) (lf 3178861))) (node (node (node (lf 122887) (lf 1026927929504596020) (lf 122887) (lf 122887)) (node (lf 1417357) (lf 8855473075661373751336) (lf 1417357) (lf 1417357)) (node (lf 1098999269653364932) (lf 1153019921904435236) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523849851) (lf 7231970441589584003104) (lf 8523849851) (lf 8523849851))) (node (node (lf 14295670937) (lf 117657945423896) (lf 14295670937) (lf 14295670937)) (node (lf 16443220149) (lf 9298239982621621616704) (lf 16443220149) (lf 16443220149)) (node (lf 105785658228184424664186958) (lf 8117206978352254140424) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926621089889) (lf 8781713136357328388164) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 10537361549) (lf 138552693194836) (lf 10537361549) (lf 10537361549)) (node (lf 95507501207548606221221916) (lf 9298276031209849946212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8120999977) (lf 8117261023746805940236) (lf 8120999977) (lf 8120999977)) (lf 3424567)) (node (node (lf 29140078370853) (lf 9150359765465805717532) (lf 29140078370853) (lf 29140078370853)) (node (lf 178127595151364) (lf 1112519959240359948) (lf 178127595151364) (lf 178127595151364)) (node (lf 1974385) (lf 9445471634152094990350) (lf 1974385) (lf 1974385)) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 1035935129564659776) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 1026930677746794540) (lf 1433647) (lf 1433647)) (node (lf 6510256153) (lf 107764152778820) (lf 6510256153) (lf 6510256153)) (node (lf 70926889492541) (lf 1071944679627145248) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429642899) (lf 138548935098396) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 1035953272043389028) (lf 2023591) (lf 2023591)) (node (lf 17248821469) (lf 7231844327605877866504) (lf 17248821469) (lf 17248821469)) (lf 141304224686273)) (node (node (lf 52229017165851) (lf 131956831289446) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971869) (lf 806222407751811080) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040943843) (lf 738667311011233804) (lf 16040943843) (lf 16040943843)) (lf 3260741)) (node (node (lf 125906229436549) (lf 8486529180390187106332) (lf 125906229436549) (lf 125906229436549)) (node (lf 745551) (lf 990890333842407438) (lf 745551) (lf 745551)) (node (lf 2023669) (lf 1062927584633536526) (lf 2023669) (lf 2023669)) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 1116999920441557020) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 9371954882630858309662) (lf 1384489) (lf 1384489)) (node (lf 15101190345) (lf 1062934182441615386) (lf 15101190345) (lf 15101190345)) (node (lf 16712114405) (lf 7231970438291049119770) (lf 16712114405) (lf 16712114405))) (node (node (lf 11543879812) (lf 1026938375871692886) (lf 11543879812) (lf 11543879812)) (node (lf 16174669993) (lf 9372062976718496792620) (lf 16174669993) (lf 16174669993)) (node (lf 68725987057749) (lf 130853897093214) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 1062939679261442084) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85232590831888008332066826) (lf 125355869110316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751533025091634) (lf 9371954913417183887446) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 130307497681061) (lf 882780300064096264) (lf 130307497681061) (lf 130307497681061)) (lf 3326217)) (node (node (lf 35736342749213) (lf 1080973871933161496) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325087) (lf 1071955126732570632) (lf 12819325087) (lf 12819325087)) (node (lf 139104396091565) (lf 1071933684510867468) (lf 139104396091565) (lf 139104396091565)) (lf 3277149))) (node (node (node (lf 1122437) (lf 878300894926897196) (lf 1122437) (lf 1122437)) (node (lf 102266259734690) (lf 9371810772940340330536) (lf 102266259734690) (lf 102266259734690)) (node (lf 8043744303020015894674) (lf 1112519960582537248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023655) (lf 1071941381092261914) (lf 2023655) (lf 2023655))) (node (node (lf 1728659) (lf 1144039662764933220) (lf 1728659) (lf 1728659)) (node (lf 417811) (lf 1080973874617516096) (lf 417811) (lf 417811)) (node (lf 1135030266232520916) (lf 6936606350433440595976) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023808625) (lf 1071960072789934140) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 51129237069837) (lf 139650862661696) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 9150666047623862812768) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108016365720846502) (lf 6051171644292049518604) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277083)) (node (node (lf 864779649745649816) (lf 8264852999531353325596) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17248559293) (lf 846775145632071692) (lf 17248559293) (lf 17248559293)) (node (lf 110621361578709332567638062) (lf 7231844330904412749838) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3309933))) (node (node (node (lf 10134560903) (lf 1144021519816441908) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 9150666016837537234984) (lf 15906218149) (lf 15906218149)) (node (lf 712727) (lf 103366106267708) (lf 712727) (lf 712727)) (node (lf 16980599019) (lf 8781496943784004911136) (lf 16980599019) (lf 16980599019))) (node (node (lf 954862087519273106) (lf 136349643374616) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1515699) (lf 9372081002112122585152) (lf 1515699) (lf 1515699)) (node (lf 105785658223678075989245982) (lf 9445372551661757775880) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 116061638510497148659695712) (lf 1071977664975978588) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 121508719730843) (lf 136353804124246) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 9298240003512342544486) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621361843396968488) (lf 9445426597056309575692) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3440955)) (node (node (lf 88255274378863047984037892) (lf 9371810766343270563868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571875973) (lf 806229005224329230) (lf 125907571875973) (lf 125907571875973)) (node (lf 8657969261) (lf 8707709957593427836942) (lf 8657969261) (lf 8657969261)) (lf 3441023))) (node (node (node (lf 110512261243017) (lf 1144021520621748288) (lf 110512261243017) (lf 110512261243017)) (node (lf 1958063) (lf 8265105209906579554348) (lf 1958063) (lf 1958063)) (node (lf 1549291054145634328) (lf 1071964475467087940) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224768237) (lf 9445804910420125663264) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 1117019164847833190) (lf 4362543145) (lf 4362543145)) (node (lf 140752589652128) (lf 8781370829800298774536) (lf 140752589652128) (lf 140752589652128)) (lf 9482770506747171700928)) (node (node (lf 52231030431759) (lf 136355548954736) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401697948) (lf 806232303356608520) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 2056427) (lf 7231970430594467725324) (lf 2056427) (lf 2056427)) (lf 3211591)) (node (node (lf 8412526037914533249156) (lf 9150620974244193681436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 1062947927880466446) (lf 1794255) (lf 1794255)) (node (lf 2007219) (lf 9445795893325266255886) (lf 2007219) (lf 2007219)) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 1116999920575774750) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 8264916056523206393896) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429406408) (lf 806234503990509600) (lf 131956429406408) (lf 131956429406408)) (node (lf 16980549845) (lf 8781496940485470027802) (lf 16980549845) (lf 16980549845))) (node (node (lf 9961448981879698046982) (lf 1117010368419266646) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16174817453) (lf 9297996781644673400884) (lf 16174817453) (lf 16174817453)) (node (lf 12839492374438441861204) (lf 1071986461069115443) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358985967) (lf 9445795905419894161444) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 102815008792731) (lf 138550008840236) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528627387) (lf 9150621006130030886998) (lf 138001528627387) (lf 138001528627387)) (node (lf 130307497435301) (lf 990866691121184776) (lf 130307497435301) (lf 130307497435301)) (lf 3260685)) (node (node (lf 53330676293661) (lf 8265096191712208519192) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325151) (lf 1153057303420731400) (lf 17114325151) (lf 17114325151)) (node (lf 1135037413930598572) (lf 9445804899425009385484) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211615))) (node (node (node (lf 11074117765) (lf 1116999921515298860) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124066) (lf 1080973873006903336) (lf 128655344124066) (lf 128655344124066)) (node (lf 7852499029) (lf 882803944261713956) (lf 7852499029) (lf 7852499029)) (node (lf 1056889) (lf 9445804907121590779930) (lf 1056889) (lf 1056889))) (node (node (lf 12147957907) (lf 1135033563021803622) (lf 12147957907) (lf 12147957907)) (node (lf 1466515) (lf 8412724209487914467392) (lf 1466515) (lf 1466515)) (node (lf 1135030266232471708) (lf 8707493781512778776584) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023743041) (lf 9445804925813288452156) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 51131384602653) (lf 15436677222) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 9372063005305799114848) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584145509) (lf 639588119208902668) (lf 7584145509) (lf 7584145509)) (lf 3211553)) (node (node (lf 1008911880453062808) (lf 6862945485923151052828) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17248559265) (lf 990890333708189708) (lf 17248559265) (lf 17248559265)) (node (lf 140203907735727) (lf 8781370833098833657870) (lf 140203907735727) (lf 140203907735727)) (lf 3309935))) (node (node (node (lf 747680011046158471) (lf 1035935129162006586) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12684992677) (lf 6862999537914772619308) (lf 12684992677) (lf 12684992677)) (node (lf 16510541974) (lf 1071960072789655603) (lf 16510541974) (lf 16510541974)) (node (lf 17114816731) (lf 8707745996286051516448) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080579607) (lf 105563585773596) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 1035945575461994582) (lf 2023609) (lf 2023609)) (node (lf 53332690051105) (lf 7231817306008113594376) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304359002305) (lf 9445804943405474496604) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 103914654638221) (lf 131956428636256) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399599773) (lf 9298276037806919712880) (lf 103916399599773) (lf 103916399599773)) (node (lf 7449976939) (lf 8117288045344570212364) (lf 7449976939) (lf 7449976939)) (lf 3277117)) (node (node (lf 125905424130211) (lf 8412670146501176623132) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670170696942895236) (lf 1112477078420455438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248952559) (lf 882783598598979598) (lf 17248952559) (lf 17248952559)) (lf 13087473688))) (node (node (node (lf 900812294652502150) (lf 126457260564582) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040583343) (lf 9150593961442522431532) (lf 16040583343) (lf 16040583343)) (node (lf 6376104027) (lf 120958292312156) (lf 6376104027) (lf 6376104027)) (node (lf 141304224653533) (lf 8707709969688055742500) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3825410057) (lf 136350046027806) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 1135043458961997944) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 8117306057544056471560) (lf 15504023779) (lf 15504023779)) (lf 3162371)) (node (node (lf 88521357582479) (lf 139654620758136) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 738665113665699848) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930605) (lf 8781496932788888633356) (lf 68727060930605) (lf 68727060930605)) (lf 3342663)) (node (node (lf 6912548903) (lf 9372080982320913285148) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 1112519959374577678) (lf 1925339) (lf 1925339)) (node (lf 2023603) (lf 7231844337501482516506) (lf 2023603) (lf 2023603)) (lf 16913031292))))) (node (node (node (node (node (lf 155655) (lf 1008913529116033048) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 1035937876062027806) (lf 15503532199) (lf 15503532199)) (node (lf 647183) (lf 1112479278249050138) (lf 647183) (lf 647183)) (node (lf 1859763) (lf 9445453626350655242266) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 963886881576763476) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 8855473077860397006892) (lf 16040583343) (lf 16040583343)) (node (lf 14832853147) (lf 1071977669606621276) (lf 14832853147) (lf 14832853147)) (node (lf 139104664395965) (lf 8707745998485074772004) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12416458905) (lf 125355600674856) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 8486511196778003169364) (lf 12953526425) (lf 12953526425)) (node (lf 8634112179769926238370) (lf 7231970428395444469768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326211)) (node (node (lf 720663361889681550) (lf 9297861658262689251352) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228243487) (lf 990890333439754248) (lf 4228243487) (lf 4228243487)) (node (lf 13429788191944845590572) (lf 8781532961585907662860) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667))) (node (node (node (lf 872488965) (lf 1008913530189774888) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 6862999535715749363752) (lf 12416524425) (lf 12416524425)) (node (lf 5839167571) (lf 1112510064977739808) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 8781532969282489057306) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911367) (lf 1117015865977405536) (lf 96217938911367) (lf 96217938911367)) (node (lf 131954281660588) (lf 8855301948771138011194) (lf 131954281660588) (lf 131954281660588)) (node (lf 123709890978005) (lf 1153057310131617900) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153061708850118846) (lf 8781532987974186729532) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 981886983818403986) (lf 136351925076026) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 8486529217773582450784) (lf 16845856923) (lf 16845856923)) (node (lf 1099004218327990436) (lf 1071931485487611912) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244303)) (node (node (lf 106113677910169) (lf 9371909843336049639448) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421857) (lf 806229005090111500) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856897071) (lf 8117261024846317568014) (lf 62129856897071) (lf 62129856897071)) (lf 3514795))) (node (node (node (lf 1105927) (lf 878307492533633076) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 8486529186987256873000) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804037) (lf 1112518861339328548) (lf 14832804037) (lf 14832804037)) (node (lf 136905708437688) (lf 8707601881097975398432) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12147990681) (lf 1144050657881211000) (lf 12147990681) (lf 12147990681)) (node (lf 12685090997) (lf 9298185939426093072448) (lf 12685090997) (lf 12685090997)) (node (lf 69825498701855) (lf 6051171642093026263048) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889525345) (lf 1062957271447486532) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88521223397517) (lf 123159530176596) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311901) (lf 9371981942711529554020) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121016361) (lf 6051225687487578062860) (lf 8121016361) (lf 8121016361)) (lf 3375413)) (node (node (lf 15235080355) (lf 9297915703657241051164) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1112518859728715788) (lf 1613893) (lf 1613893)) (node (lf 9372026984762365821102) (lf 738668410522861582) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3252619))) (node (node (node (lf 9740061028098481635332) (lf 963877535526600768) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884133) (lf 9297996777246626889772) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272537) (lf 1153024867290767420) (lf 6510272537) (lf 6510272537)) (node (lf 2072701) (lf 8781641058972081029152) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 125354795368476) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 1117015866312949856) (lf 1564823) (lf 1564823)) (node (lf 6510321697) (lf 9445426594857286320136) (lf 6510321697) (lf 6510321697)) (lf 141304224751841)) (node (node (lf 8117414157133615939724) (lf 131956697071716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 135805658841139) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906726115) (lf 6936714439023520940044) (lf 15906726115) (lf 15906726115)) (lf 3178821)) (node (node (lf 125906229469349) (lf 9150593952646429409308) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468229559387799558) (lf 882803942785318926) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1974509) (lf 8707854072781503954958) (lf 1974509) (lf 1974509)) (lf 1638411)))) (node (node (node (node (lf 1106053) (lf 1116999920173121560) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 8855401012569777553438) (lf 15503581351) (lf 15503581351)) (node (lf 1958095) (lf 98416626221082) (lf 1958095) (lf 1958095)) (node (lf 8389566549) (lf 8707601877799440515098) (lf 8389566549) (lf 8389566549))) (node (node (lf 9887652997285959254020) (lf 1117009268907638868) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745468585) (lf 9150666019036560490540) (lf 11745468585) (lf 11745468585)) (node (lf 1810525) (lf 129754385449054) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 8707854084876131860516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 13423181868) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 8486511197877514797142) (lf 16711622809) (lf 16711622809)) (node (lf 6778560549) (lf 8781496930589865377800) (lf 6778560549) (lf 6778560549)) (lf 3227913)) (node (node (lf 855771350710796430) (lf 963880281621315608) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 1062947927477813256) (lf 12953575583) (lf 12953575583)) (node (lf 139104127639781) (lf 8781641047976964751372) (lf 139104127639781) (lf 139104127639781)) (lf 3178845))) (node (node (node (lf 4630618117) (lf 1116999921246863400) (lf 4630618117) (lf 4630618117)) (node (lf 12550791331) (lf 9297996775047603634216) (lf 12550791331) (lf 12550791331)) (node (lf 14698602707) (lf 1112518861070893088) (lf 14698602707) (lf 14698602707)) (node (lf 974935) (lf 8781641055673546145818) (lf 974935) (lf 974935))) (node (node (lf 113261375897743) (lf 1080989267981631588) (lf 113261375897743) (lf 113261375897743)) (node (lf 434227) (lf 9298194943326812946490) (lf 434227) (lf 434227)) (node (lf 123709890928797) (lf 5682227753418909384712) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841393) (lf 8781641074365243818044) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 33537319477275) (lf 131954281152576) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026797) (lf 8855473106447699329120) (lf 35738222026797) (lf 35738222026797)) (node (lf 909415) (lf 9445804897225986129928) (lf 909415) (lf 909415)) (lf 3162395)) (node (node (lf 123705863938201) (lf 9150620972045170425880) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953559225) (lf 1112477078286237708) (lf 12953559225) (lf 12953559225)) (node (lf 69826438291503) (lf 9445426598155821203470) (lf 69826438291503) (lf 69826438291503)) (lf 3195245))) (node (node (node (lf 188423) (lf 1080971125033140276) (lf 188423) (lf 188423)) (node (lf 1941677) (lf 9150620980841263448104) (lf 1941677) (lf 1941677)) (node (lf 1761367) (lf 1153057305299779620) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 8117414157129253093408) (lf 8389615723) (lf 8389615723))) (node (node (lf 14295670941) (lf 123155503644696) (lf 14295670941) (lf 14295670941)) (node (lf 16443154597) (lf 9372026958916594040896) (lf 16443154597) (lf 16443154597)) (node (lf 105784551419033653416149022) (lf 639585920185647112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926621089857) (lf 9445795923012080205892) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 12684861595) (lf 123159664394326) (lf 12684861595) (lf 12684861595)) (node (lf 95509714816837451367415836) (lf 9372063007504822370404) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121098281) (lf 693631314737446924) (lf 8121098281) (lf 8121098281)) (lf 3473719)) (node (node (lf 55528357437477) (lf 9297933718055750565916) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221260487139332) (lf 1153019920293822476) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7584211053) (lf 7231970431693979353102) (lf 7584211053) (lf 7584211053)) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 1080971125838446656) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433767) (lf 1035937877001551916) (lf 1433767) (lf 1433767)) (node (lf 8120868889) (lf 135802840137796) (lf 8120868889) (lf 8120868889)) (node (lf 70926889361469) (lf 1153009474127773728) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10671546503) (lf 105563719991326) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 1080989268317175908) (lf 2023575) (lf 2023575)) (node (lf 15101304993) (lf 8117288043145546956808) (lf 15101304993) (lf 15101304993)) (lf 141304224555201)) (node (node (lf 52229017165839) (lf 136354877866086) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905906333) (lf 1112467182413004808) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846282987) (lf 8707601870102859120652) (lf 16846282987) (lf 16846282987)) (lf 3293509)) (node (node (lf 6641602578041397330052) (lf 8855464061865049227292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 1112510063769780238) (lf 876635) (lf 876635)) (node (lf 2056437) (lf 1071934784022495246) (lf 2056437) (lf 2056437)) (lf 15033171979)))) (node (node (node (node (lf 1204359) (lf 1135014318951071772) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 8855464062964560855070) (lf 2751782921) (lf 2751782921)) (node (lf 16174932169) (lf 1071941381091909658) (lf 16174932169) (lf 16174932169)) (node (lf 16712114389) (lf 8117414153830718210074) (lf 16712114389) (lf 16712114389))) (node (node (lf 11544002701) (lf 1035945575126450262) (lf 11544002701) (lf 11544002701)) (node (lf 16174817455) (lf 8486466139891008454702) (lf 16174817455) (lf 16174817455)) (node (lf 53332555767837) (lf 135805658841182) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089087) (lf 1071946878650400804) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897477251082) (lf 126455380754476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124558541550665754) (lf 8855464093750886432854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 125909316706469) (lf 8707745983091911983112) (lf 125909316706469) (lf 125909316706469)) (lf 3178765)) (node (node (lf 35736342749209) (lf 1117002668952191000) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 1071931486091722760) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399416036) (lf 1152998479011495948) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293533))) (node (node (node (lf 11074084997) (lf 878307491996762156) (lf 11074084997) (lf 11074084997)) (node (lf 128654538801314) (lf 963880282695057448) (lf 128654538801314) (lf 128654538801314)) (node (lf 1744981) (lf 1153019921635999776) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 1153006175592890394) (lf 2023639) (lf 2023639))) (node (node (lf 10403111059) (lf 1080990361923141643) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 1117002671636545600) (lf 1482931) (lf 1482931)) (node (lf 1008927827197329564) (lf 7231754255613330292744) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70927023808609) (lf 1153024867290562620) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 51131384569883) (lf 14362935382) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 9298240000213807661152) (lf 68723570860085) (lf 68723570860085)) (node (lf 135255434215590) (lf 6936615359831718608908) (lf 135255434215590) (lf 135255434215590)) (lf 3440925)) (node (node (lf 1008894837821505688) (lf 8412426952121298173980) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197728417) (lf 1112492471449255948) (lf 141300197728417) (lf 141300197728417)) (node (lf 110621361574202983892762670) (lf 8117288046444081840142) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3211631))) (node (node (node (lf 11208302727) (lf 878307492936286266) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 9298275998224501112872) (lf 12684992653) (lf 12684992653)) (node (lf 16510542034) (lf 135802303266876) (lf 16510542034) (lf 16510542034)) (node (lf 16980599003) (lf 9445579730438756728864) (lf 16980599003) (lf 16980599003))) (node (node (lf 954862087250788484) (lf 139648178307096) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1564857) (lf 1080980472224153684) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 5903651732698609958920) (lf 1843297) (lf 1843297)) (node (lf 116061638501487749844697152) (lf 1153042459476607068) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 10805813389) (lf 139652339056726) (lf 10805813389) (lf 10805813389)) (node (lf 103916399665325) (lf 9372026979807314968678) (lf 103916399665325) (lf 103916399665325)) (node (lf 1621361844068073512) (lf 6051252709085342334988) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3506491)) (node (node (lf 88255274414894044026257412) (lf 1026930676673052700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276696404162) (lf 693632415926796302) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 141303419363565) (lf 8781496933888400261134) (lf 141303419363565) (lf 141303419363565)) (lf 3211649))) (node (node (node (lf 756688309476966532) (lf 116561655914580) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745419407) (lf 9371909854331165917228) (lf 11745419407) (lf 11745419407)) (node (lf 1549304248956272664) (lf 1112519962998456388) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 139105067180253) (lf 7231970443788607258660) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 1135033563357347942) (lf 4362543129) (lf 4362543129)) (node (lf 1859683) (lf 9445453616455050592264) (lf 1859683) (lf 1859683)) (lf 9482770506746634698944)) (node (node (lf 88521357615255) (lf 138554572243056) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 1112477078017802248) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1941613) (lf 8117414146134136815628) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 9371981903129110954012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 1112518859862933518) (lf 1925327) (lf 1925327)) (node (lf 2056439) (lf 9445804900524521013262) (lf 2056439) (lf 2056439)) (lf 16107044875)))) (node (node (node (node (lf 1597587) (lf 1144021518340046878) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 8412490009113151242280) (lf 11342766217) (lf 11342766217)) (node (lf 15034073288) (lf 1112492472791433248) (lf 15034073288) (lf 15034073288)) (node (lf 16980549813) (lf 9445579727140221845530) (lf 16980549813) (lf 16980549813))) (node (node (lf 9961593097067773902854) (lf 1135024766928781398) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16174817449) (lf 8855301945472603127860) (lf 16174817449) (lf 16174817449)) (node (lf 12839366271999406669852) (lf 1071986465699643500) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358887615) (lf 9445804912619148918820) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120409073901723) (lf 105565196386356) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 9371981935014948159574) (lf 12685107355) (lf 12685107355)) (node (lf 134705543946405) (lf 8707854069482969071624) (lf 134705543946405) (lf 134705543946405)) (lf 3293453)) (node (node (lf 10625756950164884652056) (lf 9150539907251877609496) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 639588116323221516) (lf 1581121) (lf 1581121)) (node (lf 1135039063399366828) (lf 5903651735997144842254) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3244383))) (node (node (node (lf 13221601413) (lf 878307492130979886) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1117002670025932840) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 1112496871106445348) (lf 121510330785989) (lf 121510330785989)) (node (lf 991289) (lf 6936714450018637217824) (lf 991289) (lf 991289))) (node (node (lf 14295441555) (lf 1117024662070427760) (lf 14295441555) (lf 14295441555)) (node (lf 1482805) (lf 8855446067257749012544) (lf 1482805) (lf 1482805)) (node (lf 69825498701915) (lf 8781280757807751200776) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023611969) (lf 990899676470018116) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 51131384569869) (lf 16107765872) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 9372081019704308629600) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121016421) (lf 8707502790911056789516) (lf 8121016421) (lf 8121016421)) (lf 3277089)) (node (node (lf 11208532131) (lf 900812294920142876) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545760) (lf 1112510063635562508) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140203773452463) (lf 9445453619753585475598) (lf 140203773452463) (lf 140203773452463)) (lf 3482023))) (node (node (node (lf 1122313) (lf 1080971125435793466) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 7084360466799689891884) (lf 15906218149) (lf 15906218149)) (node (lf 6510272597) (lf 1071960077420576828) (lf 6510272597) (lf 6510272597)) (node (lf 17114816699) (lf 8781532972581023940640) (lf 17114816699) (lf 17114816699))) (node (node (lf 5838675991) (lf 13423050780) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 1080981571735781462) (lf 1564851) (lf 1564851)) (node (lf 8657838175) (lf 8117261021547782684680) (lf 8657838175) (lf 8657838175)) (node (lf 141304358969569) (lf 1071986461069115486) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 121506840682637) (lf 136354475212896) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 9372063014101892137072) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742819) (lf 720652912501719052) (lf 7315742819) (lf 7315742819)) (lf 3309885)) (node (node (lf 99517413499043) (lf 8265105201110486532124) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276495052932) (lf 806234502782550030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248952559) (lf 8707745986390446866446) (lf 17248952559) (lf 17248952559)) (lf 13087506460))) (node (node (node (lf 900812294652502148) (lf 131954818703472) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040452239) (lf 9371954890327439704108) (lf 16040452239) (lf 16040452239)) (node (lf 6241869851) (lf 135804450750556) (lf 6241869851) (lf 6241869851)) (node (lf 141304224653501) (lf 8781496945983028166692) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805780631) (lf 138549069316126) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1144050658216755320) (lf 12416622761) (lf 12416622761)) (node (lf 15772459235) (lf 738665111987978248) (lf 15772459235) (lf 15772459235)) (lf 3195139)) (node (node (lf 105014166282383) (lf 139654889193596) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592303) (lf 846775145363636232) (lf 4362592303) (lf 4362592303)) (node (lf 68726792429613) (lf 9445579719443640451084) (lf 68726792429613) (lf 68726792429613)) (lf 3162443)) (node (node (lf 6912598055) (lf 7895981169550786134046) (lf 6912598055) (lf 6912598055)) (node (lf 128657491869890) (lf 1153057303823384590) (lf 128657491869890) (lf 128657491869890)) (node (lf 2056419) (lf 8117288053041151606810) (lf 2056419) (lf 2056419)) (lf 17047249022))))))
set_option maxRecDepth 524288 in
private def p33504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160a0afc15f20b700cc0494fad87823eb282cc0630e2b1d8438a50578c7a2b9a03fc14b0d2901f603e800f00fd415630d868ca0a715c413a8236a0a313b4211504f8ce21282826c04b1f793c2e025901883f30b4c2f58f0b0e9507c60fc801303e10a2e02d828b0159412e17f80d0a09310b4246504783020bc2822c4830c153f5e0178f388ecb0bf406b475185a61d943a8473f8dee3f5c37c47318f9a1cc2388c7110e7d410e00e80d69fdf15cc7f743d987820f626acd0411ab235240988d76a0834104096813b1c2d410672781351bf540fe386903d8f9a1c6281dc3c307fd40e61e0804507b540de750866b1d513bbe15c8eeea06b21a443a86b710e11e563ca87bb0ed940ce00b80aaa06340c46c581371a9d40c6099813f1c5540be32e86a494b319c42c24a5794ae291435b8a58850b0a14178502d80a640ae01a8076a0531c3403150278c6e016422e432985720e541945025a04a04e4097813d1a994096812813f026e3512812cd5d026637fa2e5c5ff0ade14dc2e54929926a24a435b8930a04713a4250502185720ca280fc571046d116e31b845aa03b19b43388e68a0371c643e6870d203303ec03150178aea182a80ac22d07fd404e0e0823aa02315c411c500f859207ba3e0c7c10bd5403600c81f2a01700640f747118f761c42804c02f0a163ce2803c3c107bd4016273849e8e1f03ec034406b8f8e1c3c034c06b000201a2801c43b1f3140062238fff8782010c1ef4ffd838207d27aac3c50ae60ffa4e9c5750ae6182a4c2c9851eaa274a397c72f0f961cea7fdc01904693fe67fb83fe9edf18dc7b74ff78ade15b43054ff582b612e27f9c4ef083d3fc600f83fe9fdf072411e4fd78c261a4a01ec03d1fad3fb61e2860a9fd700740684fe9838208d27f3c1c103dd3f960a38092945728bc1968a2a9fc7136c2504fe189e63e9a7efc10500f13d4e1e083e91f59094e1298f529fbb10dc06b4fdb80a63bd23aec7bb0eb91c863b087209fb30afc07b80d09faf094c04c4fd58f761cfa3c8c7cd0f213f4e2b885c69fa33cc42504fcf8ae20ffa7e6c13d09413f2e05986949f93014c0554fc78ae208f27e2c02701153f0e0e080229f830b8430385348f531ea41e64fbf82c206f27dec02700c91cd63dd87349f7707040f94fb99f62022a7dbc671048e04fc2c28ef701193ed63da87969f670af415d80229f633bdc2c24faf851202b27d6c043088e0f627d5c17d02fe0bc23dac7a30f693ea6185810c88b303b422c47498c660e5c3a446a58c661a927d3c5dd08453e9603187238e461f2c3854fa385b60b5c0c747878f0e0fc27d0c7c70e1d3d2e3188f4a8c9318c432447af8f9a1eba322c30f0c890c5e1588111062d3e7e15883168c8718c418686429f3b12040b881149f2b3e5404547698f9a1da27cdc7730f593e6601780891f2f0f2c7cac7210ec21dc23e9c7770f8e1c9a3a9c7d30ea53e4e09a8cd69f23081c29b4f8f8c62190a7c6c6310c893e2e30d85910d153e261cd85c48317186c0c542c3855e0b0a7c3c6330ca61a822cac5950d213e1630d868e9f07194c346418b8b221a320c3c18705ce062a7c0c19f0e7b1c643e6873c9eff18c430a8f7b05b2190a7bec6310c320c0c3214f7b89fa14da3a4c65f0d491c26384874905a53de610785bb0a711d8e30182f087471d8c1d14383857218cc32f860a85a30adc16843158706194415883149eef194c3514f758ad63dce0e082368d2b121c09146918d2a17bc3484f718c6e03a47b7c42b08b13db63188615133d3dae2ff8522946b18c47b54a338c3a1a4a4d0c631134114ae31a820b0a0a14d2292c5250be214aa518ca3514621adc5194f6b861a185c3234f69958a2ce43678b3c9ecf0b5c17282289ecb2b2c5ae86b316bd3d8e0ad8447096d3d8605981229ebf00fc0494f5d8c4214827adc6e307221a927acc1571eaf00ec0494f55860e069c08643ad87760eb417847a98ede154c382c7050f5109a61348f53807a02527a8cf371e9f3cec3d8c7b10ed71f1c3b54f4d8076058c0494f4b861219227a3c6311e8d3d2601f80949e8f0c343244f458bde180422649ab840e14e24cfc30d0c8d26764ce899f134a117c4d54f43861e19224d0c30f0c8d26764cd89a108c226724cdc46508d6266a7a0c20f09fa14d279fc6150c813cf613a85c49e77142c01583cc9e73022c381c71b0e061dac1e64f378a16160a79ac2fd077d3cce38e8f318f761e52797c51100620f32796c02904320192795c56b07fd3ca62b283fe9e4f096c2cc4f25820a0342791c5e708453c863b787458f461d1218dc31b02f6048278fc13f09413c762ec85650b313c6e20884208e8700b43a1808a846708cc1ff408b8102022a78cc0131e1d3c5e02580648c8b184c3224f1580263c4e12d80948143020c0504f1188223c32787c24d01293c3613980ac9e171f443e047738f961dca784c2d30e8e1f4c3a44f07844601ea782c04d01413c0e2ec8f01881e1082062c39d0ca6031277fc7171dfb1f2c3914efb82060bc277cc7cb0e5d3bde3da87a30e3d1d0e0ea871b0f8e1d0a77ac41101593bce1fb841e818b18cc36d86a4817702ec06280229de318d410382f09ddf0e5c32f83288b7f18cc2df853b841e14ea776ceed16a6152c5274eed8a7a150452a4eeb8a7a2be2774c0e908b13b9e316862f1639) (ReplayFast.packedGroup 6 0x3bf48c847cd82a21f328c8c40b02de027a8c7c04d080e05ac096918d813e3bfc044518b838240a28c4c683089212ea8c3d1370c15461628e90f2a307086478b5181860204328bfc0fb0fb545f6017850b22f71c0c044517989b6127204cc25b013145de0e48506a2b7456c782517588a6457a8b9c45322e314bc56e516f84de08da8b6c0b301a2076c011516b81a2189406951698cb20ca28b3c453217e451c8af516580a641c28b1c4f10971458617f82d0a2bf101429783e0a2bb0a4c0da515b8e4a40f404551598ad2455e2b3860aa10718f484151559f2a43a28a9c0d101a618941685151820a423a8a7c76921c945360e48526a297179433e859aa2930f94136852d0b89451e3bb8792a28b4114305856907fd450e144823ca2831dfc3ce513f87820ffa871c40521c544f62458327024d44ee20587d8a273093c2cc51118816444289bc0b5086944d600e81f2a2671034898d0e1014144be28e9038a25b0f9406dc7d31e09035606d801101a944ae12a81f2a25340fc7de51278ad6093c11b5125804e086487490851f79448e289851907a2411425d858f8b1e0ffa890c4890c15447e12f8fbaa23b40fc045511b8d0640ee33b90452076182a88cc1792165445e02081f3003a034a88ac0432179416682c877ca1e7159412f90f2a2273e84031511182e2027a887c51d2001443677f8f04a2171dd481e808ea213087c03b51078cfa165a7ccc25f1f314416392903d011909961328f48a20701240325101808a147480350ff8df61be487ec6530d510e5e1cb865f0d5143ee27e8534a1f30fdc2cc50f79f5602ac0578059050943d6055805905e143ce2ed8598a1e309cc7ba506388fe04627ccc0370bb6088c1529063055609e40858f989df711f424f410b82163bea85fc47d217d43be3908088a1db43ac1e550e38a1e438a875c7730ecd43a628783cca1cf073c1e650e58a120f32871c3cd0a5e1d9c3b983e4a1c309b47ba50df8726408286ec4cf21b71e843bc50d98aae073c2a850d78eea40f404450d58c3a1a3a869c7730e1542c60188511216143463318328a19f0bc4866c0eb219703bc01150c99dfa027a39ac7350e52027a863c01700f143161269052a1870f64860c6210a4542fe26c849ea17b10dc80350bb88a61c2c3b983e2a173418403b50b7849a02427ecc24d1e9107661de81b880c308640308fd903b142d61de81baa16705147b050b188760f3a857c273015d42b601790ab88760f2a854c145210d429e136908a822f11fc08b50a58886182a851c3ef094142860a287cca13f145c28f860a8207040c10f50878082421a84ec7bd0b65426e23f874ca13314bc1f2509787ca42562d990938f7a1dea847c037211d424610a8064a11f088c03b506b875641aa815c0270111400e082902a9fc300bc1e54fc184e60aa27cec049013d3e6683580769dd703fc08382f0933709fc20980ae8fb7012403147d9809202823e8c3f7046d1f3605980d28f97120c24285170c151f2602687c788a60f8a3d3c1710f4e001c04f421f843e089c17847c5809a0f8a3e1c0490e2e3bf405045cb8bee172a3e0c08120051efe0408f988f77092484747ab881e3f823d3c0851f391e8e238899a8d3718ac34d411b810a046a08cc0850231045e04281168f0314fc7754115810a0452051c08301450b0615782c0813b020c04e40a58106029204fc083013d02260408088811b0204046408f8102023a3b0c7c90f011d2e3e4874a8e0f1d84383472d8ec21cb23bfc7cd0efd00363e6800c8e731e9c39c45638f7e158a3cdc7d10f811e363d187da8ebf1e8c3af478b8f761f623c4c7bb0f191c063e387008f0b1f1c3c547778f8e1dda214c7cb08511d363e5874c8dfb1f2c37e47838f961e6a2f5c7c50bd51e063e185ea8ac71eac2b144298f1210a21f8c78307e11dfe3c083f08e9f1e141f8474d8efe0fc2169c74f05a51d2e3a682d28dff1d2c169400d8dfe0032383c70700191c06380800c8dfb1bf40064f05880e020c7824f9180720f6a322c6310c891bc63788f4a88b318d47c84431886211627bbc6331eed3de631a8f789ef718d47bd4f5b8c663d6a7a1c6311e853cfe3188f3e933f18c44cf4f418c6a3d024d5c63513551a8631986a08d5318cc35446a38c661a8a21ac3c30869191e31886468c8318c432046a78c661a9a29bc6350a6d14ee31a853a8a6718d429945358c6a14d229cc6350a71141e1e2850687af0f041eb43dd87820f721edc3c107b53ba631b8ee888af18dc22b445d8c6e11721efc3c107bd0a2e209828a8bfb17f47e04fc988223f227bac2551ee93b9e3148ee6a11f09cc0bc80af07ee3dca846c437096d1e863dd87a0a11709247b950898c7a1562843c2f1020e0b2406850858ed21c32814c24903e51c6604587190f9a40a21efc045088a147c1ef50838d322d7a822c4852089420631e8974a0ff09c41928feea0fb05dc178507b849207ba83cc501004541de22983f107c61e043e68774a0eb0fd425b427784ee0bc23dec7a30f7941ce1248273038208d47b983f70aea0ca405745b58d3216d2838c4131f5d41b6095906ca0df056c836c105037941ae1dc9060a0d300bc12285111e71419e32c823aa0cb020c386872500c6027c07b8169036d418602a9060a0c70eac13e82a8a0c3015c178505f8a5e154282ec3cd0f62)) (q (ReplayFast.packedGroup 6 0x4bce0ac83b706f54bc6058810101ad4bbe799808ca5db088c15552eb84ce15ac96a52e98a36145430546398c723df42ab8551042a14240f852e78ce215747d852e582de298a971c31f04713fc624583231fe14b8612a9012a293013477e8773229202823e8c273012a003c00987d1015909ae1358096a3bf1f2402691df0ef94b7e025845321ba0f8a96ec47f0262045212bc03304ae025296dc139011d4b660b49208a5af00ac1e551258092449296ac1c1063e08ea1f2c04b07c94b4e3338580a11b04ac84652d1804e04ec8d752cf87961e5424e40f1885603c422d50ef894243bc3cc40b9817210d2943d287011d4b363c992cb8ed60f22964c3af04420aaa963c03f200d4b1600e801301ad410e020904303ed4b0e0e081f6a58300ac8bf52bf89d6137c73544f989f207e295ec12d24b14aee18383bea5730b9c16b810c9fe33fc409348e391d6238423088e28e33012438c52b791d611ac472519ba33601da8f6c03523da01da95ac4070f8901ae035871aa56705c47ce52b1842a01a2957c241011d4ab6256861d0d154a4e1ce86a694e729cc6e1850b1b9129ce287850d1bbd032e06580bf004529c622d899c94d7427c51fc045200d28ee9498a3f0a8628ea533c25f246d298e02490c900c929865388a6d0a9229ca52fcd0d0266338a52eca5d14d629841968a6694bb2974531833714bd2976199834114b91c660138718a55703940c740e381ce038c01152a9a0c2008a953c15b088e010c06c52a5805e022a7d2c0491f4a0282143c9070a9e259a141c283050e0bc2951c15b09791e9e77c8efd08161e9a950c50b0799175e2eb9236a53f14248bdc02f22f503b60768022a53b151c4a04997809202724c8c399072a3f1a4c7c6170c8d119e4c78467132211944cb446788d2119c573498f95b6263c2388ae0a5370b6c0c75299809a027294bc53724714a561fe85d70b2d1f3e3a987cea527153c2a28af4a52300bc7ca83caa51f18d431985c0a51b0104068528b81620342584c2e3160701747d94b018a16143461e499d933a1e8c236c46d08ce118c584446d960611b458947a388de1e8c2348b00947328e49458aef0a9a2be2945c54b0a9e2bc251cca3d147e152451c51e3a3c61c72944c13508fe0452943cf33093d4a1602683e4a5070ff408f823ca50303bc0728078a4ff00bc906527d80663c4a93dc411083d49e618582289f633ec4047527787660a9a1f3c453010242fc26c847d0f1e1dcc3c1874d07ce16ac26652758ad608ea939c795094549c62018453237549be08383b9037949b621d926b87961e5424f5269820a00d41d583b30772454c83080b12211499e0bc80aaa4cb0424931c2c701a1498600e823aa4bf10ec24e525d80960f8a92dc13524b300bc044525781660c7c09352559efa07ba929c6a70d420b5c2f78f8ea4a3194c7ad420980463ecc10482f08caf195432b83fea49f003c00c81f6851b0a34926c17f015d492e7b68a3507b9492637c86f70c26267a8ffc02d0a1a47fa923c571211549162778422a4870e2c810524183620d8c1df469b8c9a1a6a91fc61f0cb2408416b83931eea0b4291ec5ef0be6116c17386a4a47716e43535239a47228fc51d853f147148e691c854d0a8e2bb291ccaf50a822bc291bc5650b3548d632986a49fc711f47f15233805a09140455231811600248944743848a14343a1522f88fa1332916c55320e71c143bd47bb8f7641ca915c24903820ff424384851ee6437c11d5229873a1aa2913c12b244b08fc04752238cce12d2910c55b0cce166a90fc43522b1487625b84bd08f6199c3a687ad0b09486e1ce86a2a3b7476c7b0521987fa166290bc14b090e12da90ac26d1e09484e1fe84b6a42301641d650a588964292907c027241b04ec04450c9a1921c2a8abc59f0b3219548ab520b8e021c6a904c26d015d15a62b48567088a10fc3055207877a0aaa902d0990aba47928d0c51d2341480e89b8ff6a403009c8ffc58323fb3bdc04551fba2d6182a8fccefd23cd47de01590aaa3eb1c948f9c769079547c62b285c6a28715c48a1509da13a1d3a790c6592041075679081d4a3df085415251ed802e035a8f5c4fd0c1547a617f80d6a3cf0134203809ea3cb1ddc1f851e39e6240128f0c4e102de102c0268453099e1e948efc72d2321465e07d9196a3bb05a47ce51db872a049a8ecc7890ef1475e388819ea3ab122c24491d38a26146430551d19df646443968798a39f05ac7ce51978092465a8e6c47f200b10ec80251c580a609dc10f91c4a39700d4223900101a60364311810905a1472622984cea38f05a47b051c5821240b28e1c0f108b947060298f0ca37f0f6431084ff087e405a8dec4090e9946ee096848102da133c3ce879f0e621ddc08a800707c509de0558277015946e6381808ea36f04ec3e051b588824562142c281050946ce231819e84ef0e6413b4efb89ba3bea8d8c1510166049a8d7d02b1e1546b678590bb8096100c85d51ab81b206048c0502b8e1a40f481551a98caa1a320f0c1e10045469e16b8188a34b05b42408114a34701142458489213e401a84cc4052131411e0c19046a343097c0f8472f88fe05ac08a872f033d467e024901a8e6b11fc0b58735022946760849060a33700640fa519982d2027a8cbc16f09c246568c88729833e3f5439451938e16) (ReplayFast.packedGroup 6 0x1ac2778eb11d6e1f0485581350ece387c77e87730282376420881790156011c3e3406b80d60024754938f00564adc75893971bb24e6c75b81410e4a40f43b4808b047e43929cdc5e700d54e5e2088f22a56f4adc9c7815b1cad4ade035938f1cae4adc83a93898bce491295bc0091d52017c21b8fe1256e37641f5927aa56f1da40358049271e395c0048ea900564194200840d2712108a035c0091d524e3c72b802b1d7641a474092b702564e5c9ce8eb100d610dc9cd8fe080d7010425e84b7090a1a3430d861f01aa036407b801d03ee07d411f821500d6022a9cecebb272e4adc09580091d5241a4740938f1cae00ac855939b8ed2491c3dd8ebd1bb210349ccc04920c94e5e0048ea920d23a049c78e57005613bc7588eb721561d9c77e81410f76376295bc0091d524e3c72b87bf256e13bc9cb52b7a71e395c0048ea9256e4e5e21d8eb0a56f10dc0ad84bd096e12143468613256d4e5605e8022a72712a41ff5391809246429c7c0091d5200ac8d68eb6a1cb0024754802b0ad643929c6c47d09414e2e1ff8fed87863fb28c9c049232640629c4c5d91d794e1e0a984870822024c04b8011002a405409340099fb200229c2c6170c814e0e9ad870aa7030f047e74ff9878210fc2538ff8a3df09b48f74009801235fa330c00f1de900263308c630cc2002474090390a2e3af49bfc53326fb14bc49e4c638bc23c02330c0091d020704022804b18c63aec0138c6918ca09249238ebd0aba426429785cf26021dd43be9095042a40f438a826d03e60224031823507a204ac07b80d3016a422c3308a6a8013318c75d821900114dee23e84030e99460e2e285c3073a15bc35243d78a120f5a868c6970b81318e63182651afd319e02587c698c73adc013804b00861f1c3be871518c6460c75e91851d01318e0139301042a0864740851d223d1cde23e84a285f315ac11b41d58bce108208fc11f21a105ce0ea83cc82833aa401581410e1a1da4855414188fa102c02480a104da027c0b9838702d24dec754802b0106318c633806500c60be40fd874b0e6e47dc3b3876d0ee21d3479887210ab603dc70f8e571d52051421d931b217e004c0a0808b047e08da3d2c16f0816137423e87a4a6f7026c75b936126f3102c04f50e5a1ca16629bbcf591afd4dd6041804d240910ae2158456a6e7014c7e4803907d249ec0d48078a37b11f48de40098a1a0914016808b0e3e1ed40048ebd0e8715742e7858280131d0c122802d01161c6c3b58fa100124dcc0328d10a6e743a475493718bc24d1e1f48f00a32b05bc8ca45cb8b9640822e4c0531f924d1c7ed45c38b920fdc2e1536f816604829b6c14501fe05dc98d47c788061f1a923c275248d19ce32886729ab340946ac536b89620dc2161c61105854da617e861f05a14d9e37483091f194d9630986409f3f19447cf536387361a9a9b0cdd902e23ada815c027009240ac0324a678bb6299a181c61906054d7e1c783be86070c0c323535d86061864168535b880e45223aec75d0e394d662f09244a6af0fb404f53558bca4d4e33f859aa6a313bc25b534f8d12166a9a6c3c31dd14d2e3f88022a6931b647c65347873201e403d92810212080c178534587fa495a8f6c6411e8e3df430b91eca68718f4272895ea683185c4d0533f92824cf67a18f4700f94cee22e82db0c911e963d284cea6733d1c7a18076a39311f48e4533782760232162c037058a08940f746878d0e182a99ac12d01114cce16581f0a6630bc414283190469495e0a79256a567102c959532f8a7e2432996c32504694cae0269098a6530fec011532788a6253a992c6991d9d1f4612687d0a647012407b8169219343240315321820a01f298ec4ad01b14c6e05990b309121a54989d16b089a034a31cd31b0c71245e34c89448c7318e49898d170bd23b3c48b931d053a241410c8e8726424c2298ec2a1263a241255bc6bf156d4c867be8f3f03e14036007900c8c7317a4767863d0c714c7e01491828c731784766852f0c714c7610c82491d0d18e631c8d8520530934981472b880a0f9231cc41b2626345c2f08ecd0bd23b3c2e680272052377c2068049263e09b414882970fb21c943958727207a1c147d0855700c6086407b80891d0e04ac31c81bd263a397298fd3131a2e40a46ef85e10bd21734766840d004e0f94980877b04321c147438249211618e42b9853312dd40a69898d170bc23b3448b85cd04e63bd40078019008e42643bd87050aae154410c850920523a1a84ac405212a0f9298ec4eb12bd4c4e989931b8bc23b341398ddf26331034136804d21321df439680a0a6271784766852f0bd23b3c2e68fdb1bbe10349888d850c7a013484c87750ef640f43de8705262616c434c8ec6a62f00dc8c5531595921afc59853138b9a156c8458e87005a4364045531180663c3a987c41b12bd4c3627e85328f4b1e94396809ea6171a6431e8afea61318f44a05307a1a6019a496c235003a049a490d2e3063e02cc1fe8126922f0a7c14d82150bd217847678ecd135614bc4968917260e345c1118e870a4a25940e989211efa25bc368895b083624f2983d301004a009c04a8d84a60b00cc04a530380760252980c04b1e2e434c84c52ff82b206f27dfc3b31f7d4bf60bd81b4a5f7054c82d52f9816e05dc09152f7859607ba97ac2511ee5))) (q (q (ReplayFast.packedGroup 6 0x38ba9d1ce1d026a3aba9d0ce55027e399a7cbcf97011d4e7e13d817f01514e7623f847d19c14e6e13186890b3d44e62b59138a713098c9a74efb82763bea958c4810e99410e165904303e203dc958537783e2493c14a80aca6eb15ac1398238a6e70adc15c8378a6d30af415c8126a6af03ac072928ca5af390c09a8df8a10b01040f881f7042a007494680d901ee10dc034908525ad4c6e2089388a0673fb4011475d811e1d741a64695829605e48198694a5fb14bc39552f7890e495a978c0b3029e010416580d8a5cf122c89050df8476437c11b47078ad61c1a2cec3fd0b394b0e02082cb258511e631e8478a5cb14bc84a52e18c460b4296fc5ef0bfe149a87acfab21e94b6e33f9234a5ab056477581b4a50b0a941538305860a08a2932c5990a4e186c2cd52418ad608ec754914c8b6b10242da523f8a5e482e2e9869916ad40b6080902ca3ff174c34c8978a3c710448e04173806205ca8efc40526e947160a2931aa377091c973473582621cd28b6c04122d91cbe098872ea2ef100c8dd509b810a426a8b2c40325bd458620391dea267102c972512b848a47fa871c03121c5442601590189f6f02047db47c9880e1f22874c02725b51e8e07b87a2a1cb00d4932508d8bd2414283ec2fd24813f7e01890e887db09641f64fcb806a4bc27ddc40725093e2612892d49d7b0d6c91f428d88260a3275dc36526d13aa62b592e09c3f00fc1ec4d7f8ae645da218c6370861327630a864297f300345fc4c9387ee166a642c5e70b3531ce4be89350d8a25fa62ec3b305553126072818c9863121c0a584b8982f1a242ce4bc98ad6166a5b3c04922651e1e23e84ce8e67478c93f4707863e4984090410b8166042c1d9814524ae0c7c12583fd26de08ec1b8823902ee006400982c704111c0631185208dfb00d47ef8105028a040c83592fc856b09d497142b3806a041485042ad9f1217020ebc63d15c1003670f8bc901060ad4159800d18e600bc0eb92591afe1c5a0ebce1f17920034639802f01060ad4159804d0e021c9c0eb8169013e102c64941d783ae305c0598e1f179204ac34a936f190a04fc18f8c5c83af387c5e4800d18e600bc04182b50566013438087330e4e075c0b88c9283af0ad415893570235003670f8bc903ae00345c983e90dfa1c1c1f48039055a327404642ad96ce0ab40958135027e04ec60b8c5d186202cc085810524ca418403c46fd801a2e4c01c83e907b210dc70f8bc901060ad415987170e3a3cc47a98c85009a1bf40168c490f0e04ac7544787a17e324a383cfad190900362038e1f1792009c0248083056a0acc9058e1f17923aec6428027011204d409f8c1718ba324c23e8e1f1792009c02481d701060ad4159800d0e0e1e1c392855b0fb209b49714ebb9c3e2f24013804901060ad415984070dfa00343859019186213bc0ad90649d6f02cc0938f61072a00d408292f922113ac602092f6993b010c5b382ad1d62312401682450482022464e8c5d025604d409d856b182e30c497180b3063e042c137926520fa4dba758c04304463ac462e82cb1fcd3ac61238c9d0a3a3eea754c135027e04ec60b8c5d186202cc165810525193a067f0908d24b1395e2f1859a9c3f075c981474182a23f2a0ebc1d7049231220ebc741049a2f2401681d69bb30fa47c84741849e32720ebc23f0a1a020c15a82b3055e075c3a08d7f809a1bf2688c48523a50c6e24381550975042e0a4831a8207042c03c810300f5042e02b80550216087c03e47c584960c64138823487db15ac019c319047100260048d1107da3aa401c83e907b210dc0198d7f1d6e3a047588e1f0f8a395c77d87990e4213d4044800123a249ec6ec47c59d6e002468883ed1d524dcc6ec840b1d023ac470f803907d20f6421b90bf08a61e3c3b987c49c3f002468883ed1d520fa47c8803907b218840198d7f025604ec09a8e571c3e0414059807d01a2079c8b04e81801234441f68f531d513196287917a87db00246888ebb1d020fb475b84530902387c63287670ee61f148af8dd922ca3af275dc0091a2205f472b81691f9237640b78eb69d0305f472b90e51c3e31943b387831d6e31a627084530806133a632c0b30012344401a817d006635fc0178c6918ca43a41e68fe11d02142c21b843b1d763ac40a8848701b2034c34a8127060204041ca82f1031a0a047ba50e582fa395c0198d7f005e04b404487171df21dcc08a80070f8e3ada0bec0091a2231a463290e51bb210447e4817d02fe47127efc0351fbd439602693771d0243948955377880e00cc6bf802f21d21d9c3b99376a71f05a413680a4a25700246888037225600648a853778f923ada783c0371e0d44ae0198d7f005e002468890e9079a3a04284850b044644ac75d50e58ece491c3b990e4a6c30c3c7c747a98a5e1ea2872d0991d7900ce01980091a220fa47548f4d21ca3ac43c9843b0ed60f24285850f26c1439601980091a220fa4754905b0256439470f8f591e9a395c8e68eb0a6c33aec1348e808067439470f80091a2200cc6348c6526ee057c758905b0b923adc9b084d911e2069449c53779cae439470f80091a2200cc6348c650b92376495bc16b030e23c2872c14d0012416c68850ab82460fd40554009a71e395c00493768283102c13687d880d710ec85f400980123aa49c78e570056) (ReplayFast.packedGroup 6 0x4c5a32ac1c1245613bca3884b70c3a1a3432a865928ad30ee1d984ef03720ddca16839509de513c0c781b88f53086c13782a082fb05f48044225844640348a8417d98761ea411f8247044a4224923817c98c341ac847417d82fa51e486483b9075600bc28583cd0ece010470b947518be31846878105044642e270bc3ab005e142c1e687710e2a1dbc3da87690ece01042bb8081078e01247de917d042a385c62f8c61038207bc0f982cf0a4217fc27f90df211602cc9b6826f210d385e0248efd0aba1034a1b874d20ca027c335847b035613bc08990b31c2d51e6017850b079a1dc438a876721923bf44cb94751a1e4bb4082822328ef06f420d807ca8eb1dcc9955089844a30ec3d492470a1608fc1658159274a199c01783cd0ede1ed4a1b87710e2a1d9c77e87050766265c8058d2f0baa4222805c041020a088c805908ea11342249df54738aba17442c04225848e30ec3d4802f0a160f343b787b5044a05f49238dd7286e199c3358dd1245639faa38c4ef097108960178c3b048e142c1e6876f0f6a08fc1d9815905964e941b88667286e491c11254378aba173c2c0422585720b2c0ac943717fa088410d83191dd6089417850c9825645f24cbc0490fb63ef407b8215036a265c1504fd78092432261dc7a918763f5a7fac6330b8530ee8048577078e1494122824728e605f428585d5187539fe2778ff4987700bc1e687710e2a1da461c8c3b22f624ec4b3812b08361784a388e7f24d210349cc8cf8a8e700bc28583cd0ee21c540ac83b3048a08fc2bb83c70a4a24aca3894730b9a0aac1538f4712d21b3c13a85cf1d3d51ce2bb83c70a4a24ec20d8966a11308548445471925606f44ac80f7020a1f6c7a18d0528df1b444b4410ba4ae0fe40854fd78aee0f1c5398fd728e20ecc0178577078e29cc1e6876f0f6a14943d4946ea8e315dc1e38a7328d54d662079358a8df09146e685d5127624ac4b3841b0bc225646e586cb0aba1602a36c013003200740828077044e454aa34c24528d151ae8348fd728d3091c6e053f585964fd2a33c01d00260362a32c1c1046a0d6c25d5463a3e64192a30c2b705720dc2a2fc3f50841517612582a0a8b7092415253f5a7ea3ac2a2cc5d12375515e124823aa7ab14449ea8f2ea7c317449f054558a12462aa25c4ef248a056c83a53bd8ba24ef2a1ecfc5207e1f6a8adc1bd26ce12f2886c437214141b61d9943c9e73142479c47a9a8960ef42f484f3289a1ea4836823f05560a9c03a826d037a04ac017910d011141b6a2684f30bd20ef4017906d00ea0aa4136915aa87718c431986f8a0db0ef401781bd216a04ac0b4808f23f21c5a3d4d44b0bd20ef42bb83c720da08fc12292ed05560a9c539821504ea1ea46e5506da89613cc1de8577005e0f1ca1d8a73079a1dc4390906d011d50eea2585e92875514e2fc8520a8a305a4052533384ba4ccaa1dc3bd2875513e0de80e5037151362f49442a8970f1ca24c5e907d6510aa23c25d274d51169738128a88713cc21254418e4e50fe3bb87c8a87b097415551bb827e46eaa1dc24925d950e621d9290a86f4efc6eb499782d209b44cb53fba7f61d9aa1ac12b037150ce1f98422a86304ec811c66b204550be01784b5097210dc0958f96a85b121c0aa84b8a75f0b2c9d753b782a24eda80bc23d1fde405aa15c08f0a121c0aa14c12b036946ce27093ca88bf117c8d9538d89ba4e32a13d2f71c1d5096099812d1ca5508e2ae85cf1e6d508628587a8a83f00bc95047a9805e173c3d453eb81624faaa0ec4032561506e1e281c3004550662438128a82f186c29454158a12410aa09c161097950462ba823689ab1a5c26a540f85fa0bc2855d0ab1fc9503621d927323ed502e20492b0a81302d422654079f120c7c0a483fd02493ed67da8588a157003c0088179028e42aaa02c0ab002e034417e81b4a80708fc86f46dd8dba3dda03fc17900fd50061bd822b06e94ffe34086faa7fb120490247b1879a1ec42c353fb8ee6319a9fcc55d2379469639891a4a7ef0c8430553f5803a4a329f9c55d080a1d329f8c55d080a1dfa9f7c3910d4d4fb602c81889f5f104c0238faea7d702cc0c453e98ed247da9f3d1f71d1d4f9610a870ea7c747dc75653e18aba16129efc0d9003a07da9eec43b1a3d4f6e34986f4a68b4d147c453d9810a4f629e3c109278d03060608022a7b312048a093b0a7af0da40fa52dd80063be496e53d58ede42763da8588816f02dc0114b57857a0adc06b44c9a13a13245ab53d3856e0aec2fa86070a4207d29e8c035020202c406953cf88a60f82112c0b125190876112821d05e14f360a78126a797114c9d853c981ca0bc29e3c2c925194efe0e093bea78b0e541ba53c38ee64262142c02301620a129e0c101016203d29dfc2511d614ef62ae905ca01f00dc112900ea777094496153b9823e08f29dac1c127694ede24384baa76b0c7c9d9c25104694ec60b68481099d4ebe059814f25194ac604292b0a75b0c7c1bb51b1890e46c289ac05307d507b613d80af071e0a9a0f0c1ed03c142460089134a083011c848900ca04b021c8129040a75725944b3854312d14ea623f813509414e9e1658159274b0ecc1bd539f87fa166a87bc04121ee07c492781f7043608849cf82bb21e943de15b82c921ee0bac13bc05b04ed4e8e9d18133027e)) (q (ReplayFast.packedGroup 6 0x914a428be113ae053c0b28da1239a37125f0c24517be2f840308035005e142c1e687670ee608fc8198109042a01d4a108dcb0bc215c48298275054e08e400e9434821300d479e810900ed40ce00c804720a642646e541098212040403782f1038a09bc8298237042615cc2994f3d84e20e941504b7f805e142c1e68767048a05f45bf8db09e6f15c479e4b7f8ee601343e38e44813b088c9df4061a0123cdc017850b079a1d9c3b9809d00c2091c9238d0f29062dfa79bcf37201140569ab810c9e6f2dfc04e8577078e097413981c1277e4b0c77a8237046a088410d80590ae60ae499885ed0a41393e1e683cb0a1210dc3a24b8184e6516a5bfce4f00c22dfc5c0849322f92e065bf8e4f005e142c1e687710e4202740309247277e085493f94211a412dfe04e80411c9e091c017850b079a1dbc3da806102fa3cdc5c08b7f248e07048be8d0f025a50dc66d8667236202cc3a093b7064a0c9c0c680ef089240ca79bce4f047e02742bb83c702ca070c10a917d025a0274030924725ee50846724e4f848e01840be8ceb02fa018404e924719ea4efc10a942092433c142d38fba8e8b010412e82cb02ca4f7a249c139027634221a7c40f0b8d0c1615f834e8337092c971409d833602748be419d8ae24d6a04ec06102fa04e4834809d19f1066e03093bc813b33a4096813b19b24bdc67e40618aee00bc1e38f3b0ee21c5404e841100c2402411f8273015e3bd40078019008e016c02c90411f7a085415081ef071e503c311945280c3027479d87710e2a142c2bb802f078e1494030917d201208fc0cd82731dea0a9c152805b0609066e49d841b12b2066c0ce80631256011c14b8ef480c302742088f3b0ee21c54390876f0e8a1ed4285817d005e0f1c2498319011e09cc4908ef5002e003c00c801b008e393c03081331e6e1784a4b4f3788224e8470291b1090e4052030c12b00c238fa727c3c7046e156ca4b85cd1e6d2486139824b1dea006402d805920a608dc6198c350ab64cc479b83af0b9a0a9a249cf3b0ece1dcc0be823f048a09cc77a801925fa414c724409d9e761dc438a87210ece142c0be8577078e45f4804812b047e091c490809d0926483c0968e4f00923ef410a948c9c9f51e46d18dd1008202cc0e0908b23620c943a083fb21960632249c09d0a163cec3b387710e2a45f4804823f048e24840958efd0ede1ed40be857701020f1c9da80491f7a0854a059247211639542ad83fd0ae650dc206949b0cce027c3a68dfb02d2124c0918e4f21223d7425d540b9e761dc438a80491f7a0854804823f22fa04ac2bb83c703854ed66d9924721164ed46de855b1b3e502c6dc409d8a163cec3b387710e2a45f4804823f048e248409587731dfa15dc017826d28d60274a4c924725fa375aa4cc3c728f34f940e1546b8a163cec3b387710e2a45f4804823f048e24840958efd0ede1ed40be83c704da15dca3580490fb23ef420682150386491c72a546b8aee36cc0e182cb248e0a4c6de837b0cce50da490d0691dfa05f4a4c8921258251aa490c12b1b6238fc0248fbd042a24840408df92936392420785e128f215c47e983b50e9208e2a4dcefd0aba103404f81130e995266834817d005e09b4a4c946b013b01243ed8193013951ae834948528d552661368db10fb209d42068e48a92f0fac210470f8e1e525610a918aa81f0adca07549384ea3f1aa48c02f26660b2c7588509003a0f34946877101ee523e38a87daa91b01240e09247005e0104758918b0a120f343b387711dfa1c548c887db03263e742068eb4a9171d040b4948981f63f5aa43d01b01115216096813b1b424bdc6e2504384ba410a7e9c2751fa5070e02082cb26663ac400e81c31eba0362a1ac35106a603429edc7730e2d4b8e92b83fd25c51cf607d84eb025a067c39e8088a77b05f48348ce885470ed415152b181ee4eba0bfc69712521ae435f895e82fb05f40bf92b11fb54a862f685f70c664f6a708c179025105fe1e3947f1c2200bc1e3817f25421d9c3b994491a5e319c771417f82fe00bc18c50ff8ee61caa82ed0ff2492267c2f786a88633157428585cf20b905fe708817d047e091418c92b1277a104477a93fd015e016c02c8ca9195605fca3d822105e14ef670893fd1d3d0c66122823f1c2205f404092b108223bd4057804700b605e49de823f06324ff61de85e9054d4ef69de85e91d32384c20493fca38350d40474e1182fa10448e083c71c2251fe1f58c62a77b0a9c15283b9045138460be802f1c224ef428585d528fd4ef611f8e1102fa1aac18cc577078e0c643dd52b184e605f2708c5d51c2205f4208802f2562142c1e6905d0ede1dc42ad87b50e42162404786670cda19ac09582731dea02bc00c8237047a092c08f94711d5d4ac6017850b27793846122823f02fa1044017850b079a1d9ca4282731dea02bc00c8e9702f208dc2018e110ab64ac2a42c773290709cc77a804721314f8633693e0a7f74fec8fb548184e60a923d8c5110f6151fe82e855b28fb09cc845547b8f760ecc13982a0958f2cb45a686d1158d47f68fe8588a8f309d412582a2a89f092c829542d8032004c03c5317856e0bc2864c26d27694226300868a86334e9c0ac83b305960dc432c82b9277e4eec3d483190442186c290868b0bf213bca2782f0a10f186c3454e178446) (q (ReplayFast.packedGroup 6 0x4cc6408c831c5a491c059936d1db244f42068b910a120f343b492c320ca17a40c5841b12852e4605981c1008207cc0fb821b059e42a434983ab064a2aa23edc049005e0f1c75693e3026a1d9c3b88e1b1dfa1c543ed8eb301ee102c8cc91c4932f0304495823f003a19561e3815b295e17a432a401d878e05641d993a7059623740e1946106e2086c32c899700820f1c740801d016a07dc30d85210d1611342fc84f327fa2e4406a4e8181a2036430e844d0d1617ec27993fd17233bac1cc81b8932f05641d982cb06e25184030802f1c9e1dc438a92a9172213bc0dc8fbf072a3baa495c0c11256265c0308c3b1fbe143c120876722f6394c77e94250276386c4688eac9877018461d4c47805e45fa4cbc061018224ac4cb823f188e3f7c28787670ee245ec77e872120823a0492d927f1c0648549715041a08204b497b91611c6541063b987c91cd53a06095823f21ca3992623c061018224ac61dce4722c23a524cbc997224a143c679933122f5265e0178d011c8e0124a43813b025a509c747492b818208fc030892b132e30ec740850f048245ec095804d21c6311a740c06128f239f2623d46d20a63ae261dc99700c230ec1208c5b18b252cc7564c3b988e3114a598e8e932f01844cb8c3b0256056c3df843b1d1d30ee03089971cfa51e403089971a02012473e802f1d1e13bc9ac8e9b081a419481e876901123a0409984871c1d265e89282411a1924ae060892b005e018411f83b302b204140da8169294e00d4a1a84f31e8e265c8fc8766932f0f2c7ef84371d3a034c31e843111aa118c4aa492b87660564060823f00c200bc495917b0112143c38b871b1a023bf47d0899692570304030892b026a445c09a8061224a311c0858e0e92570304030892b1a3e4494747492b876605641e38525018208fc03090411a02143c2779449187625644958d2d0c8a51ba820c061005e44946d5c3b326b213bc74d8fbf03721034991474599a247dc3b68f3100d637b2060c0610182379c3a291b71b751d1603080c11bce08fc3a28dab19a208948058509059645ec09f8dd49b571d1403080c11bce08fc8208061078e056416581c3042a421401783cd22f61dc409a87151b564ac40345041a8f237523a2c0c100c20f1c6e48a73048245ec8488dd4818308fc03083c7018236ec8208745013a059446e474580c203046dd9041008200bc66887451baa04e48bd80890a121c6c8c58fa127c903060308bf717ea52cc06083c7295d030611f80610bc217a46f98df5243636ec06080352082088c29784eb0c7a4cfc20d895b12be14ac92a5041878e29cc98b917a91bb088c0e140c180c217842f4921b1b7637d411f802f19a21d146ea824102720e846e4917b0112070402085090e3607cc0fb8fa1053e410446e87e501811d1603083c7297645ec3df84370e8952ee98b8dbaa43708fc0ad921b1baa090432a8dc8a437056c2778df518760ecca53867b03723d0c0bf863d243625f23a2c5090e8a29caa5cc0070f8d0826104820d05e151e609f87c08973167c9cf9479097124b618f892ca96f0c7c09454778ad651da833d06721bd191632293670379461e8c484bb0cee461aa5ac509291952ce082815b09de31840de54b1849e166aa57c4ef295b0fac21254ab84c6167c3429156a95304ec09f8db2a94f05641d981bca94b19bc7f154a388a6528626f86991629527e1fe84baa93b0a6c934c295046d31860828c6124d1526e8b08d24a933071411e5491805e3c2a98bc139262e3752a46c5e722714ed601a81052769521687587c8a53f4a7c70b548388163f5aa3cc12b253d51de18f859b0d0a4902a35c68927364e249cf85672312149aa34d18f19c5516e0599453828a03425bfc76916fd50d608283b328ee3172a15c41b03790dde059925725c60c7c89e83f507fa1224149823b06ee0dc4211946103920b34305868b09e630baa10ce65026a380a8fdc1c901ca47eaa05c35b01b1439601a812d027638b46408c830166495c971831f227a43941fe848904e209bc11d82f1039204048fd43ed84e20fb29dec10121714ed603b906b05554cce38a9018a66304b409d8ce325ee347a98bc12d027636ac97b8de6a5871d9c3b88efd0e2a4732842c50921094aa60179491042a440a8e6d103233b47bc3ec517d8bf611327c9cf9319dd445e5c8810b19c540262b580d51d7a08ec00e9008a1232fdc6f3810b026a36aa804c01301a5018603090089cf3142470b409d8492445a030c06123c6018404e802f02fa091412390911cf208fc2bb83c7222f088c01b81091c2e07040f7900f0c4614842fc83c50bfe13fc86f8237016609c49544e79805e142c1e687710e421d9c77e8247048a51a48be927f025a39e44688e08a1973bf446850919b6638fc2859247079a013472a9033a7861d9a603c03500f6467403e4be185e20a0c15483910b8d2dfe1e683cb0a1210dc88b49d784ba00bc1e381c3266604aca15409d813a4022084c2b7057607ba04ec06123c6018404e810891a31d040b491e682132dfc2858577078e1494030802f079a1dc439087671dfa091411f89d722fa49fc49d87f3025604b45f0810900ea23440c991e6821300d479e8109002e01bc02b805521ca4c5c0684109806a3ecc0844be1980e4bdc62049d796fe15dc1e38525005e142c1e6876d1e62) (ReplayFast.packedGroup 6 0xae415e9418a8d70aec15c9492a8d30b7c17182b9057a51860c68120a8bb097c61d543585760adc28e81f6a8570aec15c824f24e9509e1248c3b844630eaa12c0430045508e13f84130aca176c2e2541582da4ffe2409164a7cf05549f153e585aa0b8c08653e3890e4da28ebc0d306020362034d1d700d14f3605983232799486e09e921aa7c3173c7db53dd848e4f82911c7b524453dbe7b784ba8a07140c29a492d84e6092c49651ab81661d040a891ab0f994f0e18c942300024f0c3d653b593564c349d8c52b03e54e9e139819aa6eb04b4710536d8d3224ae495877aa67f0f040b286891f5a111c8009123209b0fd425d4feb804e0b2c020804b209a018c10a80f71fd63ac2119c0210465488e1ef8045200e142428b8581208a488a998c3b527fd4b4e28492d29a23120c688532d84e6092c18f8234a64715ac89f5317880a114c6338699260f1de43d084cca5af3af406c52c580524aa2961cf8715f54ac605993cca55f012c902c40524094aa610c9300a53f11f4944d1e518cd49fe23e916524cb05a485751918052464292dcf3b246343ac97e522d8cd651ca395c52f0b9e0864286922d0e553e6e0258219260e42622c1d0991f36160a90dc671094924b62438155125948566338d96a3f311f48b251919e16457e122911ca2ab18f42298b12a29f0924a3d514b8212097c9e951338e0a155a893c4050d32137c22984d2a22f093c9ba505382da414a885c02d255d43967a18b30a15313842298b0ea12314bc2298950a10b47948ba50658c7a2bd2829c4811d353e4e88591749d37114c63490db22bd3a061fb914a8b9300e41f485c89073143450f479f906a074441c40e981d21172398c247048a39da097c3b314bd0456229816d27621204097879d0f3e1cc43bb94b902291ee63db87b90ed21ddc1e68001213139f620d8b0e9c9f0fdc8454ba797522e9c1784dab84e6449a520ca411636153c58e4c47878a0fec9324c3b806e042250fca81143e151c5414c2d82764b5a539c12d1c5d0396072915294bf09cca2e4a3d993e328c1784a3b877a13c40de49d7985a30bc178499784c60594a35492b8f7a16c23b1c0e503111a1e29386230c424b1233dc67b0d0d1d7e12582368e8b17dc3b1470f82b20b2c1b84655a95236dc09c8dd086ef110405a80d2860b3e4c09d812d19bd030651d8af915e6151c51e401d8c42113430285268017030400e800b005e022c38d876b1fbe00bc045871b0ed60f34284871700c2385c3b987c91d29002e00e800b01824a440308377060a1c3c9ee430586ee0104017808b0e3e1d7c948843700c219543878d0d19e6393c8c78ce302a202cc8d893b701b20c4c33383048e1f0104017808b0e361dac1e685091f4252548814655a52210dc030802f078e52bc0ad84ef0bd212dc25e84870906121434686130c3e035407b8ee9287a297c4714377805e022c38d876b1fbe3e8481e80611cfa34046238e4706ee51e474743778092056c277935920ca103474d401d878e00bc060801d01161c6c3b5892b079900761e38061003a002c6ea8dbb027245ec53980410a120304017808b0e363e843878cd0803b01840058dd5003a379c09f8744803b414c32a800b8182002c4eb8377001609744cb83770016097400e4377801603041bb89d78446275a1bbc0610182002c12e8cd1005e022c948871b086e3e843b594150799002e060802f210a002c8aa8c3a82e70da406b400ba10a36ac1e385250182018484890a9076600bc7ef87710e42023c0958105037a13cc0da81690ece1dcc77c850f032201841258a6d286a106c10a8f4706ee0a9c0b98a8304ea002c31e8e81251238ea854ce8f215a521474a50919b560ecc277906ea10b0304030802f22aa37226d5c0c100c200bc8298dab01161c6c7d0876b1fbe34046238e469b57414c0608061005e022c38d876b1fbe34040ac8dab27cd414e0608061005e0f1c6688dc914e608649188172a08714b479b5041a0660f32740d32b1db12e4602690e296ff385c8a787749257142470b8a7291bb10dc8fa42258442086c17840c19256030494f823f078e04ac46e809c818308944958041018201845bf87bf1d022e449ee501584e24cb25c8d17b0a122e42740c02f01121c7c3c687bf086e08fc4cb80611d0233cc686922b248e34ac80a815128d1405625b84bb09ae13b43338d2d0daf0e8431e85d30dad2dfe11f80c1125608944cb80611c9e2dfc805d00b027204fc732500b9ca604ec7564e4f99e604e46864b7f80c20894a12812b1256030411f802f00922dfc09c8e03248e1d047388169081a393a5bfc0491ca6386c8d88741072a3acc0c691332322039410a8b7e9c9f298c7eb809f042a03dc5bfcb7f0e49265e030802f132e393c8bd80890f7e142438d84371f42410c9ee4e4f85960104030802f0256393c954870d0ed20f341e58509086e4f7a727ccf30276347a4cbc2cb00c200bc1e381651c9e070c3b8821504421c8438a9103011233cc0968ce30e8240549d747db88362672112c92b008208fc1e387db020a088c112900b021201f428482cf22f6148409585f9276a3184a1547db847e0304495801d00c2265c3ed87bf27ba3a068bd850900822e46a4a902a8fb701843ed8d1f027e34323edc04100c21f6c024812b008208fc030802f078e04fc1a583430672))))) (q (q (q (ReplayFast.packedGroup 6 0x13a473d825300c235e2274c0531d56198472890291af204ec122802d011e1c6c3b584e921623a8a274d0291af2091401680531d561984728813b011e1c6c7d087170ee63bf427485e912e2108463184111d6a374c62bc921127d25c61f4931f1a1513a62bb86611ca2014c75580090d2213a433584f512c119863308f591af11986330841123c625c4751817d1d6631561f581d492e3198462b804318aa25c475a4c55882241c42f0827f13360a2c00b8423034a06a40d580d129f60aa24b8c66123c6342c208804b21321dd481e802718ae25c4962808b1cf608fc28e90f68cc3374c62a8ea30cc210042078eb5009a426429787750efa40f438a872d1f920fa420b8d0b004e3f1411f91cc9f93010ca2683db0012386498690648cc3374c026840718aa3a8c3308d0b12e2179c79184f3001218f470c89750ba63ad42b29149230a1c2c7968e7a9eb71abc364897d126219747ad4e199e7e4e147ff497180a63aac7598971084613cc00486910cd617544bb49719d66014c75585e90bc200243488eb50cd618f429789711f8625ea62acdd300a63aac1e3817d08763acc2f38e191e4607542798fe10ece1dcc62b8c5526563eec1f58eb50a5a3e642b285c1055a48d4a6686a49c33374c0298eab081e3ad43dfc04d206642b2330c0531d564dc41f48f911d6a0754a268eb30d220024986866b0a5e2bda08fc3131d51027e20890710ae20a2400c801b07fe02bc08f8fc680a7027c6e9841100a639447ac8d790f7e198475147bf813e374c20880531ca249142778f63088e400424292a32966062a04fc40700a639447ac8d7902b613bc3df8437088e3a8c0178e191a1604140db8169009a027a70cc0531ca23d646bc87bf088e3a8c017843702b613bc02494628f7f014c7288f591af2056c2778c5718aa41d425b83f9090a120c3df8d0b0cc2009c75190011f5a29ac8918e7b1d66457c98f4a718382419a3dfc4ef02b612dc241810527a2456c538466180a63944277817d1e463aca029cf4d00a635e22e4c5e70015014e0298dd30cc238642e48ea3005e463a2e4c0531ba6198470c816b1f5a0fa42038d0b004e5222029c6611c3204b462b8c5500a63a8c2e48d0b004e46ba029c6611c3204b492c871d1faa06448638d0b006a3f6c7e48053073205a48e1917b0f7e4fac0c4845f0fda143c21b8023205a3f2c0ed8e7aa18f198470c90a7825a496438d8fa1292123761f4841e8cc323746e990a71d464e1c6bc802f218e39448f18d0b0096406438687691fc210dc8d582730cc123768538ea3218e121c04d91991a164bec6bc802f0e8202cc0a891db02d206348f388dd27a1466620390a71d46431c728802b2915429e24390a7227e46642b88eb4a333431c72891bf1a16012c8cc8dd3270e35e4013901929ff1c2ca7ec77325f9466620291bf1a16012c995877d0e5a46643a051bf890e429c89f8c5718aa00e46ec83e9237d429e1fb8411081e374c75a852f214e342c865cdd907d24c3449e50a7a6561df43968715009a3cb478290a71cf5431e0a590c68d2b104434a50c7890e13bc25b8f59088e44646bc8ea32196374a15ac24b0569004600890c6a027094480954fb856e0bfc7d554f9820a05640da54f78c7a2be2a7acf7d01a153ce31e85d515f153c609f910aa9df00b404554eda656424e84985b38b9e14bc2ae84050b6553ae23f84d929d305c486e54e782d242caa72c35304754f5e9eb81f2a9c716f41cd86a2a9c30e649554f658032004c03d4b6388de26525b0cb6116c63d92a6fcad118e52d8e5b08b6295a32b447b28b6129bd2b4635a86bd0d5e2b425b1c6c916c52d8636786b916c1537e35a86ad15992d863628b60a9bb1ab435b8ac2a9b714346b454d98a16143c6b754d7806a4712a6ac41129a70fac7f954d1815602bc007820d1dd6501487a54cf890e054425b51d19df604ec8e8879900024f36390920ca56b122c9e64c698f8e436c63451cb807202cc0a8844723964ad418d53b7886e4eda8b1c67d22c5026601c8f9107b218848fa403b80760262a66d2df0b2d055e01d81570131532e30594c9888610d2a63c56b23eb15cc291409fa3ea027a999d1f7005601249998770a98b19fc2eb54c38bb2108aa60c027235952fe12d93028a0b082c2828536a81705ac8f350a3811a1c7c38e87b51e62161e8518586a56b0594059940b23610a160e08284a1bb102c22990dd25693f0e32086490be20b6429a41bf81664f1c8be94bf1e8a00dc8308fc3019a0404178821d037e07d401186211fd93f0e059917d297e3d148b58fed1f8545f62f6917ca97f18242fa844ca97b14746ec4ad3a97a2b4c56086bd16792b4e35d86d315a552f636786cd0d6a2b12a5dc041059607daa5cc6ad1265159e0bf89628a0f159c28350cb805e052c25b84370796432c3b354b388224232a54c0ad073202aaa4ac1350111524e2088422a6f301249bc548787d6517aa42c2bb0572092411a5453806a514aa3dc2b9057a05e40a28120a8a70adc15e810528a551e62fa8609056e0af422680d89e4b00d479254738ee63eeaa09c689282509ae15d82b7008207d20aec15d04d54f8e0a593e2a8df150c2a78908a8db24f42d2894480e34f9c0c2406d80e201b4011527584b2248e15d82b924e9247e15c82b7123e248c19b893295370d041998a9aa833) (ReplayFast.packedGroup 6 0xe7c07b82bf181a1d641a68d1d0eb6012c01391128eb303340d981a7035a04149f4905912fe27841768313073e0afc15b8c0d069a1d743ac8003005e009c77c8d1520c633848d18f60981b03340d981a7035a4fa482c897f13c2070411f89ff1ec2490ca08820d0fbe08124ffc3f907fa08141068f7293c30e2ca0786370c6231fc09f88e292ff416406681b3034e4fa41678105035a0e2c0e080f7136a1b844d9813f026625fca078b89181a009c7b083f513c227fc11580af287a2fba4f0c13f048e3c8c641497f936604cc09f82cf01ee278410693ed137627fc1a5896111fe131c4bf49bb859e0adc0f589ba93c308144efc4530fd926ee11f82ed00b608444dd86631ec2337c38c8da69377490c7b08d7f22411b861c582b70c661d24777865f0dc2407ca078fed045608b49e68204936b06b40d39394936726cc4da89df099627aa4dac4c7098a27824d9c9b51366130c4dd5059819a06cc0d393e9020a06b402990591a1213649ca9326a0b3014c07b80270096416463353ed8cb23dd434953eb8876341a9f4c7412546196492148e591da2394470c49511c1253633888ed91da253424b8960a79b005c108812307ea17141cb53cb80b602a29cac45b0c0210bc7b09242a03f0e2c17e82b70c660e5ca0781c50506407a0f0c1e125c1081606493948403081410053c180d6451c3e34a078812157494f44c18a5e477c57284c1140d412e29784530a7203a456e41e3820a535a008c07d0022412c0f14c59804e31629c8c16f09ba11f486e538b8ba618f45af4799a79a1e629c3c57927194e063358fe2a5f7104492252dd82de520a966c63d16a54b261ef868c8a3715ac12a8ea9038216642cd851b0a2a419c32c8fed0c1612241ff470380561c0c7e240c58aca0a2c13f94231ef602bc2e380c50b2d3f2602684071f914ae63208f3f0c26165a959c0132189404613a901084030804011527fa38610c422b842f0251196e32d86a0a42310ec272926aa3b7114c26f8472a39b176420e51bf808a07048458249282215cc84f8a6b0c1618940fb4f2988263ca2813d027015503ae3a4839d030e063481780eb024d46ae2b58238a34b1f248758f2e822b100c08a515f89c212048af51999ece4fb28afc16d08064f2c634879d000e46928adc50d1c7d45261e083eaa26711fc04292ae9ed717bc7b546058c0a17fc24645878f221ebc2c34fd188764b3425247b19e5e1ec43b683ef1fa11ec601887b0a25b100c94f51238c0a17c42264a4ba4920aa2524c5451495291e5239123149214fc52651238a9a151c5a04a478a9e150c2a48a468e5f1cbc723850f1cb91cbe285850d1c811c46218802301e61172324c5e90c91067e098872f02d6000c0cf871122fd43f6221844b22ad163633b858d0d064e2a87bc2192055435e01390d71f75439e2e385c1041e14da863c04323a60f6a3d3c12d0f4d42c695c87628f4f1e9c38b92bc9f0305b40968f812579426e9c887270eee319a80bc3e91e052a762d18b1a953305a4a5b4a7789c2505253ac7491f8d0bfe15b82ff05e1280e1cd90fc86930d2419d8a9894030c9c80b49ff93fe29d450084cb14fd27fe53b89ff0986280a53bc4c5098e29da19fc32f068a0cfc54e506585b20bac08650398782144c8a2406981f601a2819c63d22661dea568c69715a140b635c94dc9f37103ca614c478782311a79ec24b1e791ea612487a88e0f096438347a384ba4b22236c7a308d93d6e20793809d7302cc8ed4eb7808a50d2756c1c128ad3a9602a93c0856b15c415a43e788120f9a729c1451d6d375632d83fe9af71c143894d0da2c2014a378c16b09ce10ec23f900524d64b743c742e785ce3a943788d0d23c6002c9888d7a8de30b9c75280530de2319c75693e90ee90b9e1738e531baa343475c8fd91af53ae601391ad00a5386e0148f9a9bab4dc475c8dd907d2316e986937c98b3467c90742e798b237541738d0d00a610443788ead09b249fa62ccc591d72178420793590f56108c75686910012014c31e845329d638644ba897b12aa386c7ad91c3216531667ec8d7b05ce3434029840d01021bc42298c671d5a1de43be84d908fa4a7c3d0872d099a16b478242e798b6316401c83e91bb24dc40818eb900a60b9c17290fb08ba45ca7edc4870086111c3a08f63035242827e5c16902453f262e385c104da14b489646f180961f1c3be872d0de237548f392b302d21d0470d46f18de2009c7a68d7a8de3104402587c70efa1c5422991ad00c6394c07b84ef02b649140de81b70de2470c4a7847112a93e9e26f8481262d1d3620580830e99078e03e801122a6078c0684eb585160a3487a4eb3881a426c38b920d0002000c39a4eab879a1e542504ea3816a427a73dc02b1f421dac87391029ca341c414592109ba718142914d79881e3e9a685c9751e8e242a62bc5c1055a40ba4b8c66b1285198611f929089d30fdc2cb405380a640a46bc405389d23a8c0298eab0cc246dc72844e989d23acc3308e5100a63aac1328d791a16014c75586611ca213a475982651af204ec2f381d51e0644bc2088eb51cf6374c01680890e2e3bf43b98c5689d325c475184e91cf6094c6bc86611ca2014c7558fc91a170fa49688d0a9f93014c33089711d463aac72884e709d239ec81c8c63261a3ad42e7852f15e62b942f484f492e3)) (q (ReplayFast.packedGroup 6 0xd441d280bd0596278c1228c831399278e62089cc92b3031c18083b3021907ae0638363124e244c03a83b3074a02f4165835123c6076ca30836503d625644f0c46b1291251e6c08d3b1722363a48cc00b11c9244e06383610602081403a841b054a251c4094497818e0d8c1b2875a892b125c24a420d92260714106823492071d6c20d89191236153c48149db876a031a4ecd2b1256a4482489c1c511d74ca411d44bd9226246c235891083d725ec486896911d615fc0e78e0e838f031c1b080cd06ca0d8ca4f835124c2031c1b18365038e3ba42178f6e838f031c4ec836506c612f4066904d038e18c431a81eb00ea106c40941eb8c6218d4210829f2471071e25e80cd018e0d8c1b281c707221b8c81784ba838f031c16680c706ca0d8c06689d9293e0d841a88301056e07ac06481c7071a08e20e3c3c5056e503c83081c70045276625e89d1836646020f5d04503d512f6063836306ca033425e4927818e0d941b0859f06a20a5c8d5427785da09da472d3751cb11d6e3ad88e491d723ac493811111f9270e27289c189b2365a24ac9f313ba12544f1438588d61fea18bc385062d19ce19e86728b4f16a42d389f692ff27044bf89f0938327444e0853f138527462a3854d13d923b6512854d1509224636186b113f50a1e14389da8933121c25a44979122125c24c8b0a91232c1424d8b2c8eb704ac3ad88ec898b337c65c81331a11130e44884c51202130c47a44c7a062014a262c4c5098e255a4e7c38f031127364df940e83b7069c0ed49c78d6e27f24e2c9e713d21ab44f549bf84de0714994823c937b17a421149bb9eca08d24dcc10d129f087c603489192c6253c26588f6886b09247f4434b869640dc173434b8cde19b476040c78606031a0f9c81303e63c7429542bf8b364e7c90f41db871e2242063c0c7057e26e40ed829d1fd1062e25e818b090a12da143c9bf0a8e27620f5c4350cca182a0efc6b70d862d420edc9b9018e0d2c15281db03d60a1c0ef49b983be0d2c14b89470506153c4dac54712d90a0ea37890a83bf0d2c0ef8297128e0a0c4094947871a18d4107940e8507077c14b834b06020adc141890d12ea23862a2896e850718d41418f40912351840c241df857e031c0ef8fe8840b06cc08641df8696076c0638301056e077c0f5829d116228e440986350f62081403785370a7201742b6841317c10d2e06382232302031c0f3829f03b60c0415b83ab1de24eaa0edc0c7057e0d2c149829903b608d23c0ca3f07d50d3628488e111210d2e063804128aa031a19cc06105cd084e4a0854d1209031e18082d10be217b40638ebb26ba4b8415f82b70426503c1d68391069a08fc3c08339202214d219cc34b128e2ab44f68b43168a2d1c19c86ad0011251e4a3896886970d2c00489b50a824cba4dac96f0a9a29443568a528f030c0416885f126ba4b8414f82290a6e01d43c08af115da150c57747818f0224f21a6c30126ba4b841a6829f053208a403a8a60869b031c05e838f02420c0416885f101923aec9ae92e10a6e0eac409829d0122287c1a689b50bce0b9c286915b1ace04b470449b5939a14fc4e54213860202f4064935d25c20afc10982010f62204c14e82971ff60c04970935d057e084c0e28204869b26d429f854d069926d654989cd067a29924d9ca1d0a9a29f24bfc9f50a8227121a5c97f06760d2c4de854d13a125fe4bf8339138e15344fc497f955e1504517494d969e2d343588b2a928f151c48347b184161ec2109c02107f6084c149823c8427008400d894704260a5c4094947841e0fec010823c91c315342a4882c912320bc45f854b1161204e5238eed169229245a142bf87160c0415f82d10bda17bc921940f038a09bc06388130366069c7b083f507fa08dc14e84229027031c18082b7021a41848f18205031a0fe47b047b1842208123aec13d048619c43d8475b893612644a346e189361264583434d938628841a58a50857f0e2c15f8301018e0d3408691e303190d3637081c1049209bca08834d24851b86180838b057e4aec0e080f7281e1d1492180c70e823d8412480c907ea0fe41fe8f73040a00f414b82730526011c8c58509059e108c26b86ef273e1b843ad8baf177e2edc5d28bc702de19c44dc475b8eb6309c8ca8bee8eb71d748ca8c2f0eb6307a3aecbf717c61d6e1238671139d1b861678053178631fc64885ab848e19c485142cf859e2ebc5df813d176d0b3e1678c530272309a167c13b027e307a15fc38b038206cc0d381ad059e0afc4da86e10b5626cc3ad940f007a2f0a3adc053019a06cc0d393e9035a0d349218659007a362c3ad88e111d91d6e40989e9040a19c41068f751b2516ae15f80cd0366069c9f482cf020a03240d68301071607044da86e10eb6503c3a292431ec23f941fc8bbf1786081426c8b6b0c6a017404f845308062f3458a8b0f112216ac94f475b936a0afc06681b3034e4fa40d681c1069a490c32c875b04de50423adc03d04aa08ac9e5875b1a76362c6a6817108a623d23adc75b0eb304dc3ac80528eb735444a68d488eb304dca758d36869b0bb416782b71ec20fe4331848913fe081430581eb042235fa15fc0cd0366069c9f48105035a070407b808720b225fc4f082bf027e04cc8188f6107f227fc4dd8204857f03340d981a7020a4fa482c897f0626) (ReplayFast.packedGroup 6 0x287a060c1c70bc2181c30185f505be0b5410685e70bd217f43518f8f018230ec98285231bb218643398b0115022a1454185af0d72296c14b8a688243002c31c40c1841a17d42f382bb05720a44090824d047a09245e280c10016376463841218bea17a42f386030242092c3464121849208342f385f50c0e148c6ec8b01038e17a42f0867305360a7416a8f8f05be180c35182e10242106c94b4121958e077c0904673a78631e2141c7c31f890836141820d008a0aec15c824902130424288c295046908362f3820d0a22186631c858b80162f12288c20d038e157414185e90b9a0aec15c85111ea22ee45f38c79004e3f1420680490e2e3ee477e866d0142314413693b28a23179c1068b8300162da2141c5e7041a09841418639047231145fa912517890a0e16a85e10bfa17d42f48f8f0bce181c291828304c3010c1e082e1161108367ec85e10c0e180c2fa82e105be0b542fe820d1706179c2f482530a4231c43518f8f18f208a461e88392472086414e826108361a34288420d8c0e17d410681cb0a4e179c17082d5041a072c11480310bea17a47c782df0c06178435185fd038e143c91c8a1f0632106c14e82610472329434682190a2108362f3820d04a6311211cc5e7171d08360e385cd0aba3d441298b7a838f17842e686030bea0b7c16a85e70bd21a8c7c78ca90b16083411c861904920b7c17182e105aa28f430385f50a46312c6ec850d038e31d230cc2df05c60b8416a8a3d0bfa181c2fa8c3b0a4620e462542398bc2162c8f185e70c0e17d414d8223260a148c5e58dd9001631d2106c58b05aa17d416f82e305c217842f38a3d0c0e106c106829b0446148c625850d14d908362f085e70bd2106c2c58ca905aa17d47c785fd0c0e180c91c85231876083412e829d1866317c34682388b1717842f482d50bea3e3c2f385fd0c0e0aec15b858b083619cc91c85230c321482339c2bb057219ca2c5c5e1172a0aec15c858b0ce70a5414d82348b17178416f82e305c20b542f38a3d05760adc2c582191896094c5e5806118ea1866022907a8b1717842f48ca905aa17d47c782df0c061a8c2f3858b053a287451286b71445162e65482df0c061a8c2fa8a310a221a341258a1d0da2288a288ca3114ae1acc36286cb167912f634c845312ad125e26e8786892b0b8416f82d505c60ae415e8129174e2f040b6869909c628521eec4d722c9077e0ef894c87530004045438f856e0af4792436385720adc514833714590a7e15c82b714560ae415b83330682289a141cb0112ca24544b4829b0a8e080211cc3a1123d083601b93d307d24c82100c90d121214fc48341c7a7aa18f4333894c82432af43628b2a812302444ac407b80ae01ea064c2831219031e4da8974817b00bc7ca83ce8123031c16581210c46031c1b0835101220a5c05e40c18b1647d205ed4c7047102460638121017a0d941b086230122071c06480c100de08042808523298e166a100c36106a223aa060c3a5056e0304176894e81830304a0741c780ea0a7c21280c706c60d940d980cd13b6071c25d84f4838f0e3c09081c7017a0324180820d03ce033431180c707f208041ec85290bf20e94a07438f818e0d941b081c7053e2f220e3c1c7052e031c1b0835113a2106c4dd41c78242188c063836106ca0c0416581c7040a0e3c1f48524871f166c1f484ff0a4d071e04881c7018318d406041c7818e02f415b830103660d941b081210c46033416583a50752503c0e387b1071d0ea631b89b8871f024406042bfa93e4d3a106c0750409024606380bd019218c41b0835101223df20f5c8e51b01076e1c886a4838f0f041e282bf0a510486066807281230ea410640738192031c1b08363012207ac03983dd059604844938365038e076c1c781b30eb50e3e6b08d5b0a22355a0edc301018e0d8c1b0892700e6048416580c907ba02440e381db03220adc1d289b883b72f1c5d985111775071e063836506c607ac24a81b301920d84048807307ba02f40908351060204348f181db26de071c6ad8d450876277450581111555071e4a4843b1a9634e4098816b136d048618081210366043403980c706ca0d8c1b081eb071e04840d981c7124e0d4405e82cb23c6076c9b788df027630b41229420871f247446d849b122107ae039893b00e60c0c4a080c706ca0d84039890f071e031c0e38927092e07ac1d48eda892f01cc0638361121e031c1b289430afe1ab40f583911289048618180c706c212f4063836306ca1d6c090438f8afe250a090c30300e6071c49380c706c60d9449c88df128604841c781eb0afe27844b441eb838e249c063836106a2320c0f5412186c20d8c1a8832b092e15fc30c812502420ff493046199c5a04b41d98e64892f25a449288f90d86183432883170f9e19ca039c0c706c20d4418080730c6218647c783a903d703240f5940e841b0834a0741eb817a0832039c0c706c20c040f58073040a12f2039c1eb018e0d841b1836500ea240c0f5807300de125c0e38927018e0d841b1835107660e948f180bd059651848f1800b1bb224647418ec10a1a272224bc0c706c20d8c04881c706a22efc1d2940f017a26fa0f5c9db038e249c063836106c60d94489849712b201d4039806f03d602444e68d911b1a0ecc2bf8d5d059613ac6b581cf148927360e38927018e))) (q (q (ReplayFast.packedGroup 6 0x1a2c084426b8a4609ac81483e68a4709ac14f82e105be0b54171942b171e148c4eb94c1191d148e0058411005e01c497d947b1902304c21d813508fe48449358ca509ae26f2288c4ad08990f9ea158bc484d740a403085f500d215dc3038521053e01c45b4802b1e761dc438a826b17420d8e208949684d70124796910317620854135429f86c60a7c8f180690c0e17d4a13852728564c442c58b0100e2173c4b34363a84e01a41b1942b18e10d8e14f85a100d201c430385f50aee14a458085fd0b9e14bc5a0429fa3c601a4a13946b18ea2fec64a87c9189609863ba87691fbd093636d859680d308e403491e300724dc46ec83e91f5a0f6421b8523049a09845fd8c9523a230ca130d1e326e201c41f48fad0472376401c83d9086e0f047d980470a46093415e82b928be0b8c16f818d0252109426b829f06c61444130878f1dfa0f9c5f8940b181d0d8e2298c28853f0b8c304845b05c2181c9b8853507d245c2126c2e305be063430186a90c12116c17086070a6a01c46128c8706c60a7c12645238c0e17d4082807d044650ac2914511825604ec09694691f5a302a14fc29f02de05b45f6941917a90a7e5f88c7d02d65064607426182760ae415e8efb093e11ec23f8129181d061677f937880d301a413041098cd60612034c0710c0e180c17082df053e042413f80690a6e170c3d586a480d3104c13f80710c0e0b8429b8511047202bc211816900e217141fe855b0b86020416f82e305720af426b91830dc606241548127042a04ac0348c25225a30a2288cb8716ea3bd4057804702d22e2c15dc47d18d1042614f8239078201c42fa82d50c120b8c2fe82bb0822108c78d93e50c8e116c0848fb3008e14445c38b75172a14bc84c87750f2219cc58e8453171519ce5c584531df611bc4d145118bea0b5432385fd00e2009c2888619190d144626b85fd010201c4288920f186614bc84c87790f4230a4202847d08a644b454e84cc8c3314bc980896f0a9e25b2288c0270e2e1c6c3b98fa125fa406461942bba8560aea1b1c45318f90aee15d85fd053e08e41e080710bea0b5420884230212135c27986471f66011c1b18c81190e322c29785cf25990d8e04082e105be0b5417183630a222e3c6478a3d262e3292288c2e30c12116c2fa82d50c8e01c49028ca9192a125631e85d508a62c821b1c47b08fe11f460782b9057a384215dc0711e350a7e11c829f1716114c03882b908224bec2118b7509ae45dc8d88b70853f0aec2fa82d50c8e01c417192fb29660434614829f19310aee11c94c100961f1c3bc878905aa01c417182b7057a4beca598f1b021a042461b863d1fba476a11cc0710bea0b5430482e31fb208e41f4864716d2116c15d836325f652cc5d6810d179e2f0407d863d08a626921b1cfd905761044038842309ae08e41f48b6900960b8c304845b0bea0b54323860705c214dc5de8bc108fa1f1c22991650ef605a43de80af04da09fc5e5852f0b6629045e28229051e3ada15dc23902120b8c1f483c105c22c0a084c3e905c20b5402283d50452042214fc63d01f62352126ca0f1422169450642399fb22f04171860908b60b843038c630a6a45cc5e5420d84e65212100c5430ff1071e038860705c20aec17182bd0a6e017499485c4830b2b445b08ad4821301c430385f505c20b5432385371025030602081ee80e3030411f86070c0617d416f82d505760b8c15c82b70bc2179c2f485fd0d463e3c81481850396148c1008bc517962f3c0e38109046a08ec5d68295052e09cc1fe923906e6106c34580710929080606085e7030a17d430381cb0a460b542f48f8f05be180c2f086a30bfa08fc15d82b9048a329411a8295052e48e420d817f040225cc2a0896a830b179c060823f05760ae40c2829f188906162f485e70c0617d4106868b018208fc2f385e9041a093408482d50bea3e3c16f86030bc21a8c15d82e305720adc9f38235052a0a5c139823906e22f7c0c28c4d183a3014258816b02fe2402106c5e7018208fc15d82b9041a0a7e28882398c0e17d415d82b703de07c40228520841b40a4060823f05760ae415b81c706e60a5c11a41c7838e09141238c38838f2ec41218bb482130ecc10640c185aa17d42f48f8f05be180c2f086a3053e04242f382e7194a17f406091e30472071c303852f06c60a7414d825d0a46311491c8219083628c452986b9149d0d8e5378a8d1512106c35b8a78853f042406091e30472071c17082df05aa0b8c195829f04a6179c5e292fd0eea40f487487bb13ad0a7e19581090182478c11c81c70bc2181c17082d50a6a179c1268229188a0864297829f1442294414e8362849b180c2fa85e70bd21a32106c6030bea0ae415b837306e20584345410982120a440608ef5008e0b542fa85e91f1e0a6c14e85e10bfa071c2ae857723c6173430384050a5e08342919239083642643bd87bd0b6214bc126850d0e562d0c31e8b9a849b313431e9314841b0924084c5770c0e17d415d82b9041a148c29080450211083616a85f50bd23e3c06084110bc217f48f182e1056e4ddc114824d041a20e4626424d9506288c2a08a88841b03048f182e105aa104415b937704520b7c30185e10bd21a8c47680c123c60b8416a8411056e4ddc11485f50bd23e3c2f085fd0d6e083491c841b1365083616a85f51f1e) (ReplayFast.packedGroup 6 0x20428685890f5a1ecc2488f31273a1272370c02d02560c144f48cdf027e336c67189e10b9a010c1ec8fff0836142437091fc892313942488ce727e6177467246e18cd6339c2ee8ce5261a14bc37049e996e62dc404084ef13d233644f685cd13ea3374800844713d614249518ce119c6199c20182450b1248743d6855d0ee627c467287c71f5e330a4fac9ed13e7179c0be8ce293e31dcc3e48ce093db13bc212944b088e0faa4f5c4ef2002111c7b1851920ea120c81c49e996e22dcc27787cb19ba05f467189198bce52b23e5d0011ec60f7c3e54305825607cc182813919b627a448c8cdc817b10dc05e491996e62dc40308ce30bce098c9c48919057d27a60f98b7316e20f048008447267e14246718ce122c2330c20889e313ce336412294ef0e3e1c5c3da87730e861f1c7d78ce493cf400448f909e93c7121432b84ba8163338c5b98b71076605f412e944719ba1c3c058865908961a2a4f0cb7316e208fc1228cd902fa4eec1908cdd213e110c05849dd966a2cdc3628abe93b73cfc9c2900693b314bc58749d7a61a2b724e8d09322e9273631e91da939714e47bc82111de924ae297892b25f927262b593888b3b34442ce49bf8c7a137c23b49bb809626e63e384030a5e4db24dbcb3d167e1b1456249b58bb648da4d9c2db05ae063215fc689057d05ce0b980d28baf19fc12c85d6934b14bc9868b5293471224974496b92d6166a1acc359047525ce297886c92d719e43428fec92cb0fbc2c0495b88fa19ac8bc4281838a0a0417c49598b36166433385091d55255e0178689269e165c11f8f3880ff01fc0bc801701511c1e0a48706929b1e443bf922109411d3623e874c82a7054c7ab4949801e0a4614880ac928719ac7da9380924f089415443d7886e0f5a472c55d11c919460a884870e823ae40c643a58aba44aa0a6d0670b3500ee0a6803a863b194418b40b18596010ca3380d929763ac405a80b1213e08941d2831d06e10c862ba832120252496297895a923f02d402081650596110406c41c9863e08ec0e489d8923b24744fd86bf13cd247635c86d113d524661fe918923692456a5481889227137c8aa4911887e40e2032c02700c913266339147217d0b162ec85c6833b067438b41f383e6380c1628df9099240a46a2824500c237f41f48cd7120700b488e931e89930b146fc81f31c06240c66b91e31b3e01344888d45048a13246fe93711bb2381428485838aba173c2c144c983e6380c264891192064c4466b490f848a3f12484c4451ff1240e1628df903e6380c3958c631c0923962e7912a8f633c6486244c980c23512260c0491e590b1616292471c090b160f98e030b9e15746018c01080a14bc2608249058a367c8f18cd725fa42543bd826d0f7a07b42d885e91c0e1a6470042c58982092429781f31c06173c2d082531a8a02046018c01013601340058dfd008a4ed42648dfb11ca07043e2909929da48143be826d08f61c548df82c519ae009c86b93010f6204ac10a843f28ca3f9a162c3e91e0e0b1483048e583e6094c6a2809b001637f4124804d0a5e4264537877507d240f47e28cd689930f041298d4503e6380c1958247150e17a4703866d15161a4432b92c8898309240f982531a8a10440058dfd008a061c6cf8e0107ee14bc2028e030b9e16849da84c9082e106426044c99c0215742d0808114323ab4845839704da13220f9c5e711ca38140f984111b3e01344818cd724fa35144848df904be52f487c8dfd0a1200bc82049099206335c93e81f30822367c02688e51c0a179c29790e31bfa0fa46ec8039084a4c341ec824f1a8a380464984c3095a381c33f8dfb1ab2059c12089ca920723947028903258a37e2481c1f30822367c4728e0511db2d9c475c7d325f9236e6d5827300323bd20f9c8db19ae07cc6fc88e5258a381246dc1f31bf207544728e0523c60fa46cf8b911bf907ce4728e0504a635140f98cd723c652f46cf8dfd005e2dfc99541f383e643c46cf41f384a63514013825f11ca38142f38b670e4e3e84881821511b637f48d080450a3a07ca46dcd4516ce1c943b4802711d60f3446d8509273507ce18181f291d7300c600851a91cb03146cf92471bf2239466b93711bfa3f7c3b387730f923802062c40f0bce0312472d2471bf208640148565081e179c0328d9f018b03149cb406580964e0c03248df833a1d9a46dcd45215a37fa46ac02f026a11fc93548398ce243ba3e7c2191c8d1f0e28e93ba8f6304ac11f80871fd635620f6c0ad00b20a940f68224850b010414242c1855e0e0478482c08eb70e2c3778355077d1cfe1df935f07160492371c399219d18461cc93c8858318441a082c08ce7185c9b040ed81e603b2304c0e30121181e1af8f208bfb3a04846458b8cb63e1c2cd453581a6035c16581668a470fbc26c925e8987168435585d30d324b0a1f3c4df262d04261358069021240a45dc410980d209ac038860305be1824171810909de4f8c9ac92fb08b61aa40c784c318d90426034826b18da01a41358c6b0212314409f829f1706009ca158c71048e023c38e8f310ce201c430182df08fa52942508c7909ae0ef439f946b0d510426034826b18d650ac0408c71053e2e0c084840f18da281c63a4109876601c4211806904d631aca158c7100e2180c2fa82df05aa13cc7c78c790d4a)) (q (ReplayFast.packedGroup 6 0x93c00544c987821322424d14913c120ae1e283c1111620ac2a5854f115a212445d49e1852217341f98420913f0a442e6812307f60f141f9889f1382171422c853705b20b941df82a8938317341e2801500360fcc1478279084214dc44a8f4300ee45224b5c7d30fb1227e14885cd07f60fcc29685c5051e227a490c0271f49227e148888b878a0f042a185450a7a20bc4248828910f0a442e6812307f60fcc44388091116083c2e28895051e225e2a18545105d083e1e280150036116429b807705ca083c95d82a8912b17341fd83f30b8a22ec147854f1055222e40883c11b1208fc6ce93c3049e366a443c81105220f1400d83f31982221c6a18ef5015641c429d9293108e3672443c29111161c2c443488b8b9a20441fd83f31dfa1dcc9ad89211b39221e40881231aca0f049608d8890931854505429185221fe411f83c50782178429987f5109214bc76848498bc2179c40885c91b364f0c6ce429185221fe2423c7f50b4a1ffa148c01b07e60a4241bc35f047520d61ac81ee90230054787480b915e20a42a788b0865f0cbc41b8335108d0cbe197832d106919861fd83f30cc120161fd826312d519869478caa89933b44251c52f0fe9048e40884ef0946048c1e184570992277c76b44c988761faa251c3c308ae0f044ef8eca835f0f141e083c318f231ec33d415f811e3ccc25141238246057c1e083f329a5048e7ac81af086e0f0400a83c3003e3d14226861d0c4a202c8b584c90246201440881b30cc120460af83c107e62782330c66106f5201600488111009048e0af83f907820fcc00f812303522782264c3f90782007c76284c9026a38a409181a91481202e1e0812b02b205144028ec50993057c1e08d1b09923b2a402c3fb004200bc1e587710e42500c04741af878236240af8cc1005610dc1e587670ee648520afc3c10786283c0af84ef08ae06bc7ac844d1b2e28bc067861d08a605640d88849113e00241a08866835f057c2778a2f147a0f0c0af8457141e005400d8a49035e221c03b88051e8e11a4447415f941e0f045188f5902bd202600a801b2671057e0af8a2d141e364440489c1111120261f98a0f08460f1400a801b270a041440480770bb211646ce852f13ed057e51683f30846283c1e283c302be222c9c288090bb23674299852f114622ec238846510163ba444b4809878a0f041e18d9b1eba142c45088b108e211944048ee91129222e5e8807107f20f141e083f3096a16346cd850b1116186c2904a2d941e10dc51e843b149228b45234a498876056c523cf591b2128f650783c114633d646c44a0f94620f0451e8a0f078a00541e1801b035e01e403b84571d96106c7a3845908a6226c44e8543112d28c651883c1147a3b14520c3c10786115c765845309b2224a51eca0f147a06bc00a801b00ee3d1c1e184570fba1fec23487ec947b478c1f985c908450e161c2934a9463056c507c3f9002a007c5078009145e51c4277810501a20d948374a2f878200541e1801f020a4c4a516c3f926a1283e3ef881187f20f0400d83f3026604fc4088a0f26d228b47628c8d1ca605f462a8eda945b007c1fc8133027e20441958a0f024e0fcca3884ef0cb212dc30e8f230d19283e1fd83f9078a0f041f98e29183638c460c947109de12dc224903b0015204609f813307f20f0400d83f324ce38a460d8e31183251c4922858d02fa38ea19ec81110ae0cf4439445b856e283c9fb81e080ab015422d430584ea0c12383c1690e0d0d76010823a8253007c091835d02510b162b2840f0589045627081149457097c6424a2981aa50240684a258bc62892513c565081e17649ad4a2589e6524a511c47d09b64b3a510c40f143f27d47bd85c0943348c41e64a15942a286453f86b514f92876297920b17a1286635d86cd152928565478a910d6e29ea508c2e50a6e0ab2507c3c520f128361818a3501ad282e293825f0a4127fe633948f0ef91846202909686170c2c30846d98ca6184c36c868c93fb042413580691841211630a8520908721143628842816f015405b4999a5960fc21c0c42d0899037606e83810e1111ae57f846b15d5004601a801088d711ac238846515b226647b88ae293f73e7c0a187390ead27de45d88a308e2202a048c0ff012127d62e0820f0b8d27ce28e859893e300b4120808a93d7141429b83c5004527a6760850d1d05172e0f28f72892300e41ec43b784ea1d7a182c5711f8e1d7c77785ca816304ac18289e919be04fc66d80b119ba00bc0be89f319c6098c248843b09ae0edc3338bc893c30fac20f46e188764b3a1dbd39d259d0e9633f82cb04ce4bca058c12b060a27a466f813f19b602c41d28ce3076e1b8467384f32926330c3d58ce5273a477a370c6e104a23362370ccdf19c619ac0e586ab0a1a18f42ea8e1916922d747b59086876f27841db86e119cd0ede5b98b71076e13cca538c5d27fa06e4083861184061842370c6ab0c7a175470c8a8e874b02c4095830513d2337c09f8cdb074a12469cb83b3294e098c15394e103710e96095830513d2337c09f8cdb09e6339c70c8ce10c7a114c1d9895501d2470c0da40b18bce04ac18289e919be04fc66d83a519b227a42f480b0874b338c2e6812b060a27a466f84910cd6339c2ee83a519c91246370843702560c144f48cdf027e336c67189e10b9a) (q (ReplayFast.packedGroup 6 0x213c0e883679e8e20b21acce870cd63a0a1aac3c308ad0d360e3835d02460f0431c866b1d060a6c4f488290782005400d8f43043201dc68941cf82461b240e383fb00420d641b381cf24d20d7441d88af06aa15fc1a6884e839f071c1ae83c10b7620b441d88af0afe073c74345bb838e0d7409183c10c7219ac74185bb06aa15fc0e688288b770f0474181c706ba20847be81cc86b30f0409181c706960fec0108015106a0f0409181c706960fec010801506ce32741ac81f686cf048c362866700e60fec01083b706ce2252294c3fb0ffa1f7c1bcc1c70d220dbc010883686cf08dc1fd802129c6197c11d43658c2e11321aec3c507820d721b0c1c7078a0f044228021002a3df47a381f486bb1854294435587f600841ac935c869b0f0431c8e8703a620ea13cc0710cf61b620edc12307f2005400f881709761b1440a867329e90406231889a81eb0d9479a40eb853a08da03ac61d01b101ce039827907f6008414b875e80e709e4039835507f60d841ae407387f60d84010827929ca3d2c13c81c7078a0f0400a83f3003e01cc1a880d101b23d74210914900ea0d32039c12306c209e49b981db07f60fe41bc82cd1fda19941c883c1038e09e416585250246076c00a83f3003e0ecc21080eb01a601cc080914881d70fcc21080150786006c00f80cd2292478c03b80eb08ae03d410f43619e9609e40e383c50782005400f836106ce03647ae8299069909e613c829d07f6008414b823686130f1442a427987f6008413c8293053208da13cc123038e0f043fc9433078a17542e98ecd1092202c2dd83bf04f20c2429b88970fe9202e1e08015003606cc03b947e8b770fec1e283f3109217142dd83be869b0d3440545bb85b214da29dc3c50b7614ea3cfc1111c2907363cf81cd039e2132456c8ad11921afc45448ad8d961acc455485d90ba231436888a8913f3df49c28f4301ad144630e8510912b231c35988c491170e747bb488782461b143599293118d198664e866091031b143fd486d8d8621a242ec6c50d96229a42ac5b90a65208e1e2886d08b2208a424c3fb078a0fcc50841db87f60fcc94781da908f14f42a0882c908718cc3298fec907f21c429f886a85bf0b7c43d482b8a8e2202408c843107d201640288308cc30f141e08021002a4954197c6150a4d071e2f381c685bf14fc44041c78cc2071c19783c50a66048c1e082d505be04244fe8c5118ea0efc1d08972865f048c0e3824f188e076c33083f30a35076e1e28533078231dc29785d31171071e0e383fb0bb64ae20e3c3f30bb6410c1f983fb0bb64a3c3308123078a0f040e388b908b214dc1a682e113ea076c45741c7818a19841e283c1002a0fcc40882b705720b5416f82e10212314414f81c70a6e0efc4e0832f10b920461f983fb0bb64a3c09183c50782211c22c8537069a27d441588b103b7204451583b725be076a423c3f307f6176c94785c1112a26d44088f1c9057048c360854f105220c4408c3fb078a0fcc88d86531f09198609183fb07820fcc330881118ee176c94748118c6a14bc2e985e711711fb63f688bc8cc3179c330480590461b1441747ed91761b1443647e390ca220436288828cc3098c1fd83c1002a311c9c4880513fa452c14f8b8318d608540258f13177244a490743b7876e230445f86c510dd132642586bf10a9128e25186bd0d922322251c8c30d6623021dbc3b710e61b0443843b78d9e1b24462431b8d9e229a0b9c1230ff61b043fe4129826a3852091c3c102e6048c7678c7b18f204a41f9831b0bce146c623431b8782048c0b98ecf18f631e42f3880482e7048c408831b1b36179c0b988110636330401581231b362f445e7812907f60f0c1f985990b36311c28492e90ca6287c50c8d9c8637048c18d85e10bce17244e584a31dc90c6e09183c500360fcc18d800b1dea02ac3fc90710a763b949498846863709ac1db804b005e04a41fd83f30b32311c28483cd0ece1dcc84c866106350ede091817302520fcc5ce8d2d0bce311c18dc8050a35048e091806106360f04091812907f60f140108247048a00247458eb1076e116426447dd82de4632091c8110782362428583c1102236240b98cc100560f343b88715078220446c48173198200ac0918f0b1ac90c6e09487e282e705cc1e287e9083620243fc87fb0a9e150c3f084590fe905ce0b9880905230f0c3fd847108ca1f7477487ec841f120486e41afa2c2365a0b9c021002a006c00f934a825304a41e184571022277c6cb4129825206bc11f9291086e0a4411f81af254a1c6c7d0802f041e005400f8172825304a40d7820f04b209446fa90691b9904a618d823f035e4a9438b8efd005e083c8c791e702d204a412c82511c7641a4709412987f204a218dc123047e06bc952871b0ed60c6ca0f8e7282e7012c03180f702e50c6e12c820e8523083c13181af23c6018469641af8782083c4088d89035e378c11f825d23c63a2c4818d1a835f083c0d78290851f1f4ca0541af878220446c48c7b0246398463c813b025a0a3c7628e291fda06bc224831a85230f040268407102236240918e61041e0fe400f82511d1600b48c7918d153238a2147c3c1102236240918e6107f60fcc095812d1fe238a2107c3c50522227c107828f0a7620aa107c89f110e0a442e6812300363bd4424820f0992) (ReplayFast.packedGroup 6 0x49e2c9836082230f041e184af06c903c609186c5073e005400f812b068e049c1db82d10602050c068880f22d6034c166819910c20df4088881d073a48ec078411187820f0c08889fb091e11320a1c12b0246049c42e82d106021b140a1881d032a03340e3874910c106560ca83470256005400f80d9111e0b3424d886106fa04444fd41278256005400f81270ce63df406c41278256005400f94f481e31fb4093862d0256048c42e82d106020e7c1db83470d8a0f141e1848f08920e0c43082b106fa071c066880f05ee06644fd8111103a221c07885bd113a204406f81ff0e961d5418a41c7868e04ac00a801f10a2034417982c30e8e1d4c18e881d02870e740d48762824f18b409182d1073e0edc36283c1078611347a28625247a538c428889d10220abc17982c306fe07fc3a3870901c220741ce86a480e720248a4403d80e600f40e6812b002a007c06c867301a101d603a88c10da622a203ac6c90d962292039cf7d007b1fec0fa803d024601cc1db885d08361f8a01ec03d003e073409583f900ea049c03981c702460f141e081cf076e21cc19e8639061219a433587ed028620641ce86a50bde148441f41cf80e607d4438403d80e6048c0e7887110ea1ab4439803d063601cc0e7803d10e2048c43a86ad10e60b7c0e6812b002a007c98e403d824601cc0e7887110ea1ab401e8872839f048c31e812305a201cc16f81cd00ea0c5c0e781d304f1073e0e6812b002a007c0e74317839a04ac0e38015003e073c3484075839a04ac03981c70246005400f807505be0cc418b82d08663048c039807505be073409581c7002a007c43888750d5a21cc18bc65904a20c5a16fc34d206901d60398123078a0f0c1c182df00ea2174438886d10e501d60e6812b038e005400f825100e90b7e32f81cd0256071c00a801f06023bbc16f835b062f4ab406c42df839a04ac1808eef07f6197c03981c702460f041db830929c61fb497a841b0a4a0b7a0a1c85702560fe41e08111062e3854710875706ea12ec39c81430326033440042cd878a0f0c77782cd07050c061fc801f0e92049a168c8950d8a1ae446441f5868200f60e38251039a01cc091803d03a61a4201ec7e5056e187c421801f02560fe409383c1002a1ae41a68863095a0cc4069830103a638540fa82d1007a207a1a0c1cd025601cc0918015003e0364068861d1ee20c6c25683410da21b3c1a688a506bb18cc32980711fd90d06433846510d10c6e0e682798256005400f80d90c3a0f041e1844c83eb0cc43cf41cf895a036409181cd00e621c40e784ad038e09440958015003e07d406942518c3e19641ad868c83eb0c0430f81cf02560fe41e0801f024e218419881d305a23854088881d007b06a4726803d025a35d20e9c3fb00420dac11d41cf8256005400f834d114e18cc329834100e23fb430e861f01b1073613c81cd04a201cc0e3812307f60f141e081cf0a4217bc30d83b710ba074c44a830929c61fb40fa85cb100907d620d882a83a7071c1e08123039e0f14290861b0635073e0e98279039a09440e787df00e6048c1e28021002a07d422c83670d8a0d743f6853f11650d7636883c508b212c41ae853f11450d9e0e981cd004200540fb81f504f209440e787df02460d9c25888a705360d021b3c3c5039a00540e9802103ea116413c88bb04a201cc09183b710ba106c16f41d384a209e40e94361878a0f04422427986c207360e787df039a09e40b2935c84f3073412881d3839e1f7c0e381230ff61b143fe812309620db430f8f83069907360e787df00e6071c09183c104f207340e983b70c720d9c46288510afe19b441e81651cee074414d880486cf074c091831b84a21b143fe41d3839a09440e787df024612c40e98341063622921a0c6d30da222fa0e9c12304a207343ef81cf09620d3431984b304f20f141e180710cf60d9c368885106f207440e98341053620f21bcc34d078239dc1d0832d1c82218490b8eee86cf2224453846f08c2201c9a68892869b0d3445586b9114d0d3636886bf118d0d0641386d1105d073612881cf0fbe071c09183410962184c0e6834d0db2190c41386bf10650d3631881cf078a0f0c33d82d51f1907361a086130fbe073c25882790a1209440e3812307820d343018c3d0d1a0dbc0e6434d8c2618c41e283c1078619ec7f686d90cb213240e88e77065a216c35f8862868309e41a0885311060d347a38830869b073c0e383c103a23a1c09183f90baa4e14460841b09690d0613c8251039e1f7c0e3812307821b2c1a683410c7219b41b4836710950da620d87e886cf0f041b343418d920f04427834106cf07440b28e76869b094409186c906ce094409186cb1e8e209c20d882484f309440e787df038e048c1a683c5078212c413c941706bb228436888b084f30f141e1863106ba228436986bf115e09e445a434d84a2048c1a688b30d921b2c45788a1083621ea1a6c3c1038e1492128c0730fc9073e3ef81cf07f601cc128837910e5094603981c702460f04128852510d627a4335863910de14f42a5882284a30944091866700e60d2e1db88710d8621a420d886484a30f040e383c5108a048c0e383c10696008400a8f4727ad073e3ef83c10246071c294834b039e0da41ac825106990d664408122869b0f0409181c706b21b241ae834d115e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc2464661a3aa0d12063c0c70a9e238232fc90b120e152448644dd89ba256232bc2e51ef60ab2316c0b300d2011412e82cb0c5a506c28b924e8c9702c409a84c48c7f04d4058463b8766070413987c5229e1ea43af822107ee43d2185c1b9037a0c2c15341c384ba070a317c2cb02b24a32316d2b5214a4bc230bc13b02723aba30ac13f00a5183e05980228c1310c44ce45db82d205ac3a08d4e8b97111c8229203227d1716223836d13cd16fe24192e88647070419093bb1d46008a092c149064604922dec43f220116ee21e84390f3516e610889ea8b3b10bc22b41f98c7e18ec0fc45959afe42922c7c24f12990dfe00c837e8b0f08fc046457f876653e22a6cd0323c6372a29fd249240d14f628481c68a77167425d4529933641c4146828b082605e400c83048153093c05445219c1a4b8c02945119b8e478c67f44f99b8a478c67e44c984c649da1b3c367031902a688b8dab04e6006415380ad01520ecc649817922d112be122824105cd128e3c8849c893704fca524491a56642da232c56b269e0c5a22dccfb0a1a345a22cc571270511360e08316829b096c2b58f150299112623d8344884f491c66943f38a160fca1ffc52d21a10fee338800886cb0d940768ea487f3088c9df809c87e710ec1e4438f8ce225941c743c5a2c235b21e1c487068d0f062b58259182d0ede24383508747090c338813d0b0d0a8e10a82a28723458467f438f8ce23f321c2c43724350e0e2b58f2686ff0a2411b43798bb60de21bec0b529910de61318679246d005600a845a816f005405b4375802a163a1b6c01513c50da600a939286cf00548664365802a1b8a104c01504110d8600a860881db0054076406d802a01b2071c01501c5078600a81e086bb00547944359802a1c42142c01505090d5600a9144819700540654351802a3f3a1a6c0151f650d2e00a8656869300548b64347802a3caa1a2c01507fd02ee00a80ba804700540114341826a07ca19ec0af00b20e740c44333a4e60f22198c50d0b050cbe10e90b8863b1204a74431ba0e20064a27809e862f15ac0a643159dde4042184c6351fe90c0638a931e85ef19ac36a42f5827e413a179c0150166509216fc14526dd0b461038f7a859b430c7c842c382e2102c09a918c85832c4c35c8b1485631acc35c897a8523013420387350006463a072c9b301ca0632108c015041608440114279802a40bc6ea86a48403259c2a6897483ff11f483b4123825a4414a054073846e3dcc8a6401fa2c23a1200dc13b0fb900563f480150836007a00ac01b0246005403987e50ff207fc36787fb0c26210c16a934883ff006c09180150fca1fe435e87fe803707fc00d801f00e61bac10041ff803e01cc37387fa8037007c03986db0dd6006c3fa4021826607ca00fd433003e048c03986e503fd007e00a80210fca007c3f8402180e6184c010403d86de1652010c7f1002a1f9403986d30d7e1fe41ae87fe803f1b443fd401580e6005437686ef28650056039803d04d6005430e88430ffe0b0c3f8807307820f0c2888015802a1faa00dc3c504f214ca00ac073078a008400a83c30036007c1588123058218cc32982d126960a443fc82cd0d9a182c30987fa852301cc3298633078a0f0c038860b0c260a42168c07324a20b02166c26b00790b06158812300e61ffc16687f90d6a0b02166c2b105860da43f842c3824601cc35b82c1a6ce1fea158c0730042005400d801f0dde1ba41c242af805e46e213cc3fb002a006c1f9801f13ea27ac2e041ff8042005400d801f05224d2a039c07304f20f041f99497078a01cc22c87f504f21fe411185430a7a1fec0ff87f284f30fec010949c80e71f843fe807304f21fec2a785e90ff109e603987e10782005400d83f30bd21fe421083eb00ee268430a854b0fe508166ba86711b0107fe1e283c1065d07f61c78c6083eb098c9aa41db882226f20e9c3070409073e1a28348839b100c8d941c7805e0f320ccc41124cd065e20791cc832b0fa4248417387221b72039c66700e5050e12c9476824f041ca02411182621bc2080c5010d0d03c631892a081c3514c37e4075a8ba3e62039c12300e601d401080150036007c3fd86c3269501d63f4841b00ea048c36087f880eb01cc0b988be80e73d2c070807500e62192070c12300ea0d2a06fc17103e5037617e838b06a20efa03ac12300ea1acc3fe407582460e7c03a87e300ea048c42e839f08360eda03ac07500e6220a03ac1230d960d6406e80df115a01d4a7185ef0c86044206fc0dd01e20d640708101024e106c29d888506aa538c2f7864b0cbe4d84321882510ee21ec401887910b221f417a81fd0c1e037c317842705620df427c41278202048c36483c5094622bc2df88b91e8e211a080c1230d9218549b08127111a20341aa810081bb0d6409180dd02863d1c0ca84a3083622120cac1230d920fec1f9929300e606547bf81270b89065643f882510f616e42a0887c8287048c365814281bb0d6409186cb01ba050e45680751e8e044608888a1024f049c3304111904e0c242a088a281c30f041e186170222076c22640dd86d20d6409186c9078a0f0c251884110360d541bf889b0c5e03840a188af193a1854416936107060bd40fd880d10be065c158833301ba0e8a0a1c1230d923d1c4168f7d05ea07ec42781d10581) (ReplayFast.packedGroup 6 0xfcc6c5487d9e5e0f2421d8d6a90f74e0400447d5840a35d4121858888eb10ec23a41c382ca070a37fc04d1bc110e621c87d48b8b05942e245bb8b761bfa43cd42d0f891f7612e87dc908b0ecc12588448e9719d4427452b8a5645bc87d46158c2a3a82381c5090e050b7e0bc82df2232051419283f529a1049e055800f024d02c609680b0850309547548f75223e1d2c140839305fd16fe1e08347064216fa0b0c16104c61a249d28fbf019a504a182c991060921dea08843524860a8219cc339196921d69238cbe826704cc058487390ce3302262c15b2546484c5384137898a04d409b8cb4850b01047ba874b05920a12438c27b249918ee31d87ba90df091c67c486d805a3402218c5130fd2411421891868923058c248472982d61ca48e747fb95f21fec4ca486b848e014a434d2471ad5219e33e85e5109d21961de8a4a8e03462c3808fe690c705e4904486182f242ba42fc39706e514ee131868902c214ea42ec12b088e400496984ba90b73d9c35348598052464a42bc447299d215630d8ffe90a7009c40d432782d20c9a419d3870e990dc69238cb2829305241d9824b063e21141b8861f0d1615d441948518cce213e2b594b08fd3010c7ff91d70fd20362426c0fb1ac1210e28c8842909702cc021913d214a475a424d2e72165211e127856b008a14747ba89f3052a462a422c14927590fee33583fa810b02148964843a2b2198241ac24710691fe612387f89083519ca5d483fa202147487e483da48e370a41dc169238920de29288f8864f0c9ca2248359f6e0fbc3fc421d888e4a8a0b8c037043a01da08dc48102e2046a419d261227919e623f8d4e870345ac1c080d28b3719e42cd48319e8647b2417cf431efa3d1c79f919a905b18f42868b48865b1bdc37d8eef06060cb2415c10525fd20a64a6903d2449118e469895308d2118c4ba8a351295209e2978453163520960b481e2825304a475081331c4104a609f8128904743ac99548218efa1cb494c481182a2204240fc02b2325207600093c09037173c8dd422d845a46c240cc1870d9223ea40bc1c106cf0d9c3a04155890e05543a08eb918924eba1b3c4870082054475c8366902b04ac04948119ec23ae49e8818c869b100c94442e185c60b8402e834c901f03dc88643ff87fe1332406c0311011202e21d91d0901310ec87687c8900f013404184030f9207fc8a38522900b102c00d48038a560d6200dc027003520062868cc68fff14343a147fda386409a3fdc46915bd1fc621887f101b10c8e02283228ff304fc97782f48feb17cc6e947f3a7e20b463ba917480f73dec168807a8fe33dc406847ed887e274a2dec06904be0f7c2de47eb8d321faa2dec51d0b7a455a3f5c4df0d8d1fa628e92e08d8f1aac59c93ef1f0e1b1a1adc61f06b51b1e92986c68cb7196c350865d06891f960b487410d911f8e2298b228fc3196c7c385968da319647c24185830a3f1235bc39726c646aa347c9f11e66126a19fcad3067e1a3c36886bf16bd1a3e19f8ad3159e1adc565435b8cb20d6c34746b9956a2be435c8afa8fbf15ac12a859a8fbb056408293f48d771f7435d89750d6e25e23eec96312be1ad44ae466388263ad2325c3f518ad185e043864a889b09542264601880a24aa175c60105d5159e30b93a085730ae4331415d9e7e159a0a3c15d028d09de1708276802b188c00a479f8b42412a3cdc5a1134914d602085348b1b01c42c642eb8bee28020efc4d703bd09de17582768ec752148df45f18be217fc347476195ae2d8c57c473595ce2acc35c846a8d9f24fc4a085431279198e33184330c151ab623586ad205a2ada356caeb15d21ab457346cd8f0a11ca364c6c91bba396c0b58e228d93037c6da816d1b490cde19b86cd0d921b3c4bd46cd92621b0449945679efa3d1c0f8417f925205fc2b386d112f91aee36686bb12f91b1639a89608cbf197c36286cf0d7a25f2362c9750d7225e219bc97712ea1b14497432d865a2a9c54f833715991b1e4ee86c716761b3c56146c78d921b1c3608ac0856331cc15894b91261132e4be88fd099625521cec39d04f11d5e0178f968eab271444889c713f1084e109893a8ea726dc8168b3b0d662b0232fc92f12621ad449a42018cbe08042a7854b12d10cb654d8aa5065a2ac23a5c1c104aa07da1ccc39d0732171a19ac0090e960cd46c8474b827e04cc718433f95a63da459a86b9157d0cd609b8d54839f0cfc52e81cf15420cd4554433f873e0cfc52e433388760cca3a3c0490816440c391c72301411ce682283468237046c00380a48e6b2574360895e8037012400d4711922a02aa24bc71d1e623f5438b8783027605bc20584971df505360a682f08e1300d4307449788be125a37ec03525023a92378d0610c1d1bb602082cb02b203fc945427d84fa0eac153432f82b6041401b848701664be475c93c7065d1bae09f910b1e6642fa374d2df0cae1a9450f443da1b61f1a21cc43d08721d82157c50f055d1b9623f8135250d06fe01b8105056605148e2817b037d096e77e9450829b00d49de414784b605340a3809686ff1594838825906fd037e0b780de8da7013436946e39dfa44c236ec17905bd1b66059814522a51b4ea2091108d8700b48c74687a92a48340f9467b9e7e3ff2339c403279d19a696f8605091a17cc2934665816a)) (q (ReplayFast.packedGroup 6 0x6dc36c82ef05d2063a0b9c859031605cc0058d1708b621be122888690b313bc0ad926f006a041431994a70db20bbc442417389de056c2d088590b92002c92285db113a0fd431981730c6a313c91f8c4290b333ec61f8632831713bc0ad844720023d4c7ed9075289642340c583b3294e06e49558f671e7920868ef8d2c8f73009c7eb477782d21d0406f44a7894e0d1a3adcf7d270a0352380c4ef08491a3612784648bfb40f448745db89de24622d9c86f1a0116c68b98e6a866301341228330820700e41f482cd0bf2040a27fcf4d00c50a3e147932a81bb2084995406380c634ec06e81de8717018c6b580631a76077c2d08d8b09fe0e2c4a344ff90b232e223cc02925b90e2e6c5837b87d200e40ca8dd900f610ac8b943738ba622920d7c3e903a903768b08d8a80c7077c03180dd04be179c0d785a11a7a219c6a1858b11450d4e2f19050835f03740d7835286c332ec2d0858b02ba2284660435390e6176c015910f067f45846c142958cb6245a06ec0dd1a7e157469e84091a7a13840c884fe846713ac23c4231890e0d9c11991b083cf09ac5dc40dd81ba013420681e704da226c0b780a50e4e1ddc44941e784923dcc2b985a126fd07761818f6d1fcd03760d7819101b9073e02284472002077407a8359133903d6071810c81bb0fac02283df0b4209240e08359067e0a54276841b13b6196c07a80dd052640040f383530aea08c40e7936b06e5073e82a94df039e00221a9c249227e0da491584ab06f5037607a822103820924022843521160a9c1c580dd077e1d6c0fb835307a2527a07ac249008a462c7f382a505560f4413880f501ba41f4a4f8eac852b01141b0908d13b612dc14a8422896f0704124804523163f9c1e8899d01c646021b0c1c104920f7c21a908b28220ff4846900107a212d425b835f0d190cfe02281c106b216841fb8417082a3ab4845839704da0d844cf829324920cfca768d9a86c30704124804523163f9c15583d106060d844ce44ff88a64f64440438d82de22a217ec5730e0106be01b85a1044606bc2f3825f05560a949da85fd1e964fbc13682fd1a7a48fc6a142fd90261034026932b0efa1cb4052816f1b2e09462e9863d0f3506be2d08223035e34fc297855d0b9e101444b8d3927861ee411f85b30b6209b415285e91a861a6469e41af9ea608bc2d085e9006e20bc11180370322385c12487011fce17fc27f86a11d5a094406e82b1035d08be14f8223006e09240e087011fce0aac15285f905fa0d841c690b880c7077c1178063114e32b469e8c670ef21e840e68d310e82219c0b491271a8522a60b58d4e914f018c45388728bb703ec20692dd0bb63f5a453c0fb1c360f12439c04d21321de43d08cbb02de449c439406380c634d469f872b1959154e65e8cb7234a32ea031c04d078a154c07d802929fe018a2a9c04d10ee32ec229855302de13842f484ed1426470c58841fd805207f22a9ccbd19824264286855290ef173c65e468395be106456d422f83be08bc69a81910b4214bc44b8d390062143c69e88930eea1de43b487a1079e073421b8d310547121c408422f845e077a0c6c551031908be7a982a30bce265c0c8818d8bce00d47a9824f291a15ac42792df0d0601cc9208271045e408405b818c85473d4c43b88a704960a8a43bc04d1ea621dc6c290e31add21de43b88a797220f1243bc04d10ee35d4a6d82430b05229699585538c7a1dec382905e8aa3179c4e442a390ee3614286852f2656173ca76877b0aa209b43828d890aa617a415148779ad20fa401c81951bb201ec2158876913753b46c94877a2e635b20a6c1c10492403c43b827104de053243bc1c1049221da445d05f20e64caa443c04d0b0505ce2779471111605cc0dc4319890215741a641df83be0c646ae931119de4b141298e428633077c4438f591a760c6465c488f8ba6420218cc5a10a5e4bf4962877d1ad61cb40208f0504da43846c6824906324ff49da8d911c3218f44b748879eb2077c2d08d3b0a5e4cac3be872d23ce05a486581e31a9a1b4c6c541df83be3d34699932b0efa1cb48f381690e82037c6af41df9eb227f40ef8887195a2e94277888f1a7e4b1492d8d350f9634e2443c1df0b4227b42f4889b07d6084e109937c83bf13bc7a98887111e077a363c6990d8d084e98689ab1f86084a196c4df12710c667ac8d8100562ef42e7850b1e760c643b7823f0f6a50dc33394471aee19b46c885e9077a13cc18581450659228e0ae88a18ba6420a447c88f0bce27b244ec5e322c60fd4922488f89de41bc082815b1e9a16842f3863314764fbc31a8a1d1785221e7a68bbb0c67056c44341fd8c7a223a0efc52f09de0f1c0ef81051f7e02720efc3c71e9a5364292906f020a056c7a681fd14763efc31a85ed0bee18c43198bd1164e1a340ef489b8a5e3eec3bd870502b613bc22390011fb6512c28485cd0aa608542f4818b07663efc0dc8f3d2555225e44884531a792256229889091274cac8ba8d3c912306541f48dd90856275a3dcc50b0f71223e10c850d00ce35ec2ac488d9ece4172444ccc10e5635ca432c5e910c9154669c932b0a5e18f43bd87050aa2142470b94da910f07f4837488582b604148f1906f036e0eac0c745e58bca481a185c3bd240e50ec18548838136002a440c8171a6106360c6874090ff) (ReplayFast.packedGroup 6 0x154e39785fc86634cac3ba877d0f5e1c542608cf3048a1ffa109d2c519dd034e3ad860901a507663f28881265616b44b5418b8bc6510a06ec17303b2062c06e410189e642d206ec0dd04260cc45c8810089ab162c8ff410189aa0404a2485e7081a020c026870703fe156c95c41018202136423e94eb1102437434c831782d2078c7144101820a179c27983bd105606f40a2948d049e040418b44d5866231bc26a8d1521ee04fc09a86150216388a26acc6f0662179c082932b0eea40f4a78805302b2098ca46884f0216007480443318f7e179c2d08e8505ee512444b8e8a85ef136423e94eb21ba209470542138426002c19884d909aa154c17b86391d9e345c2e9863d0432342a17bc4d90aba091428685cf0e8648043d98d1b0f1618f434c82f68aa7149420685a109e60ef42f487d3111a08fc154826d0506345c22d85cf1651135626c847d09aa477c992888089ab041442d433186623b1a109c00b1d0a224c74340dd842621b45c8840d1d7e154c27983bd289a0fac08290b5037a4cac2298169028a1de406e8e210f4209b424084d510c921b62f385a11d1a21b474988978ba621ce31e869912ea494c4bc486d9d0600bc27983bd289a0fac08290b5037a1f240b4812b0eea037481e826d011e08fc9fe485da7b653c241dc66b105a14349b28b4a8aa7179c2d08ebf10e63b12109c21311ca002c76042139d1e05f4741418b83b227f40b982130b42154c0c586f91c321c1e2f3932b0eea1df481e872d0e0e3f1411f885c8e0f179c447932b0ef21e843ba903d081a341469494f109b253ac8e480090e0e339a37cc5e710751ae628c844b1ffd0f6e37c8a030df5062e02183db0d7238640c546c58d763e1c362418b8b424cac297877d0e2a21b40c584c10166208431e85d3113a2d4a436c88f112d1ae62d084f3077a1f4c44682a9047e09b435c94ed004e21b21edc0430b4217a470c889b18b60f6a44dc5e90836226c2d0932b0a5e062c3be80b30e2a130441084e50c7a2cc444ec2110a712086694847d1041226e9a188979d3a3a64449c47d23bd062e016932b0a5e1dd43bd877d207a1c1438a84c10c7e023c122818b1a59154e1f4819508560414a2693850086376403d83738a5e45c457a84691325084e2d083730426179ca46824f261a154c3e9858b258a200e68e923f1a451f4e27983bd111a481a2a9ccfd1d1a319c3e9885c8427010c2d085531d1e3a34229852f0426173c4b6880312a5084e2a985e91c32224c20b8212912716847478e9323be18f4297847b12de22267aa853286e7010c1f48dd9032a513403d842b06e6179c8b98ed70a5e174c579437387d251346ec8f3f020a065421584670886010c03d85a1020602647b582e907561a84070848d068a10648b9837290e718f42e98699291a093c79f858b16bd21762068027233a4c0235cd32b01ba1dd40b4903d2381084e2d082128aff34749858d228aa74b141988d1e86e71ae476b41d993fa05cc03181d906e6154c42e85e700c60faca43944d03aa21cc2bf888907ee174c31e92b915f12176031810510e611f426c885b10ba1a64440485980622162440c40d2656114c983485d9722362242dc4d908fa13cc85a816921b9154e1b985e700c6154c0ec85a10afe086442e8e191102224c2e9863d0d32295442d8b5e9127010c5e888891c3653ac1fa83fd01ee355433090a1091612242cb94ab21a9222626c847d22ca53ac0b490b31aa922066cb92fd0a5e174c819485d8bce168441dc4f3077a223412785e48aff103465d932b08fa136422994eb21ba1de465781690f4242cc26683f50d323c8c2798cc08aa7010c2f383e91bb20654a26933d00f610ac42e85d329ed0dce03181d906e615fc2a947d5996e32ec21d883a8aa701342a9872b21c636122bfc06303b221cc26c847d21ba1f540b4857e8fab013499590e30eea36143d7850d0b9e1f521b9c37311020762443c47d18ce0f9c3ba93f11b3522060268083110a11f4443888907ce2202444c083009a221423e888709e617a421183f509b211f439594eb21ba539c6a84887a40a32f2442ccbb0e56364a440c8891b350dce02183e91bb20654a26850900f610ac1b948739722360a1b9c37310bb45cc6cb46b98ba61ae241dc47d133107666b6883b03b232ca42cc43b10a24b3a0ecc4d908fa53ac1f391651a8e35cc0b4814509e6076241dcd6d09b211f42d08035020a14bc22994eb21ba224441d8d468fcb103404191e5265506de97080d8831b139446a418b8ba618f486c417382e6123c0ef818b031a06dc013840d10b2086489287e514c521662f385a1049e219c2b58e450b164ae44508e4a836f1684800930d258a179c2d0824f10ce39142c5923f1c95063624781df031621645c8818b036e06346764859836e39043dcd32b0eea1da436cd4b5038d06de2f385a120023d4c986824f10ce33c42c5923f19ed062e24781df03161b640db912511ca397236cd2c51c8e15742e7932b0a5e477c3ba90d708f61ebc42e418b891e077c0c5872f036e123c0ef85fd801621bc72e41b7801639020c5d0011ea61424674886f19e505ce277815b091e077c206818b031e21640b981b7295e009c00593990bfa18e20dbc02700164e64743903d01161cc41d994a7037203dc0b487b8831f13bc0ad926f0bb6058401a81050c66))) (q (q (ReplayFast.packedGroup 6 0x179462e825a828f02740c8809b0236094c0118cb703b2360a08dc09d0bce064404d8147007103fe102809b0322077c08d802f010e0374011809d0b42097c0f785e70bb6512411b815d0b1603fc1d9825b8bce3aa4a4686d10fbd08de2ed85e704be1684a24815d0b16228469141ef813a064404d81df010e037412f8205023600bc01185a10082179c2ed8d1d289205742c58ea91eea07043ef80ff05260d6c0f74205813606440ef811b005e021c06e8023013a103412f85e704463174152826d22a2011c8068509089a0f340f1825b0ecd046e04e81910136077c043802301ba046c102825f0bb6179c2d0944909aa3b12102c11b0322026c0ef8087004602742ed8ebe8237064404d81df010e0374011809d023607662d0803704be179ca2e82230bca4ed4976858b22a241ac91f8c7a8237064404d81df010e008c63784f11d7d02767ac81d9110607641f8843b013a08140c8809b01ba10340418bc5197a364c024802b23ee11f426c926b0ece4b3c0958efd1df246f42ad8249038208dc11d821304da0c4c6cd80a5023619bc0b48d51280e0b9a1f8c1d90322026c44181de840b07642ca848f0aba103404183f10a3e08122cac09b0322077c0ec851fa6561dd43b4941e87e311f4a1f83f0840b208c43f41d99eb2064404d8023040a3b1c28f8d17081a16540ec8ec08b2b18e468b924507ea1f24369877d1c4a1cb48ee90b2865b014ca2c8eca840b0cb42478191013603742d08205076609741a18159288e0b2c387857f8cb21a2c30e861b10810d0e12e83b309e617a49fe906d04e24172102c205065a123c0c8809b01ba0d0c23e84d90afe1a443fc8009049219ac31e815d12f515fe27985e90b9e25721a1c55d27c2014a102c32d0aba064404d80dd004610340418d8308fa13642e7820504ba0d0c6c4866b0afd0d0e0848159042508162e781910136008c6c184d908fa123c2ae840d010608146ba83431b1215fe34c863d0daa1dfc3eb434388fa157427983bd0bd22afc8de87ad0f1e16141a184a08a6716843f5432d8a66026c0c880dd0046147c2d083eb065a0974229804102b20b2c9da87f122e10cb628f83eb289a0cb22a9c02727310cb604d819103be1f243ba85531d420024277832c8aa71ebc81e824727ba3f1468d4533813606440ef80dd0046147c2d08ebf09de52bc2f482491d96057431e830b10d6246a28fcf59013b064404d80dd04461f740c8809b01ba008c04e44f189de18ca16fd47b05bd04de0878136899700dc417411b8816046a262c403239112ee106863a88df0ff432542eb8c060baa0fbc5f503ed07160e2916e86fb103c8f8427785b209da05cc48901710cd6284881283f318a40fc41ff880607fa185c1c107660c843e286a302fd076623e84d903b10bce2ca8a3e80470c2c01c89fd004509461a5868a83ef17b42f985ef089629aa061c52f166102469c28f3f147d008e06180450b42211c124837b0046145c0ee853307b6024412883d9083607dc013861884a3168428b853307a24df20fbc251104106c62e9879a835b038c02e40cf89ca1d4a061c37b008a168412481c10046147c0ee835907b64ed40618091019e0f6420a841b0cb6200c01380ff076606ac0d881b311c6428426383350c7a132a07fc2ab054e197c10a826d0e8e3b5a067c249008a077420685a107a2110c06786a70afe24f44a08937128a11a42d78920819f0ba413887628123070402283590492008c0ee80cf133a041c07f81f707660eac04881ad01b23f9c059821b05261d14921843483ef03fc0e087a900ba0bcc05d81b9255653841ca8434819f0f44779846722de03fc02e80ca8187211c277844702b63f6c3e5837d133a0ba41d9846e804707041248045231628fc0fb821b0886030c06680cf0046017417780ef22ba1d8a1edc4f3077a17a41ed93fc88df4aac0dc437d82b6092491584c5097613c48d48a70866315742e7824714b10c2e01c884700c60cc4041830b1b2611f426c888729d6437427983bd1aa205a40a281b886170124041855d061653b4902912d028a09b423d8bc31ec21d8c8e1837c86630dec1988cbc86f70fa411193208663013420680830aba0c2c0ff8bc319760fa4070430b8aba0134206808323be07fc33c421389e617a41854125891604920b9c19b19d500e606e817308de084c01c83310b5a0dec23e802d10124cac2fe87e50eea156c81e81f529e239321bdcb911cb50cc67218e451c8200bc404421380720cc41bd8553042514ae2b5948d049e14aa2a9c55309b211f499581d90fca22043ba855b0d3240f467b94f103ea33aa2a9d2c519e1084e01c833104260dee2d083e91bb20654986842b0aa60dea2d8c3e90bce06bc21283f703ea13d22a9c19508560fa42f381af084a0fdc27a81f5265645c43ba8453207a53c4029437ba2e6398a198ce431c8a11f426c833119d2076620681d886630dec72240398c12154c304833107d237640ca803900f61424215886f0b6118267218e4711263912237c0dd00c6355c3048d5f09b211f42f3846f10b2356a237cd5f0c2a32c426c847d175a2ebc633852f1c3645943ba877b02d2037c3c8870508de4754a46446f8432179c7b0812b291a213c28486670aaa11bc252461586f6357a304cd5f08fa477c6b045fd972239842e9863d296a222a2d6cb911cb1) (ReplayFast.packedGroup 6 0x213c3338039265645843bd80531a521e3427586d680f3179c2d08dd907d23d4c986842509ea1b3c49f86df28d901560088039265645843ba903d241a347200fc01f002200e402a828f26561dd43be903d0e5a479c0b480790e8202fc6808d1f005a483205fc01100724cac3be872d23ce05a43a088e50b9e477c67e847b09ce20d492b8cf880f333644728ce280ab010c2d08dd9032a0fa43fa930d2182140402a806d832a02fc9a0806d01c5015603e80791eda01541b9401f813600440058039003e05ce8b08ec6803f004401c88e5003d038e1f48905253a432a050c4af0b6500e600880e3010e026c01c88ed014105368bd902b042a050e28493b10285028607180110092017c043809b007201040508023081a002c72e855d0b9e07040a6821504423ef481580f50e1a1c2c095903d1dfa3f143ec824704da393484582cb277615cc7ae80d4829b01049df918b1c9a1424123920081c7026c0118011010e00e405080e30f7227f4611811319d9036e06d932a81c702840088087013600e4011800b1cba33b401b822329da09b4845824905f902860088087013600e442380e30022021c04d80390142008c013814d0a5e4c0486b8215277e402a0a6c027081a020c95792fd0a5e4c0423d877d21ae0854396812b277e3e748e3902481c70044043809b0072008c0e0836703e6038c08dc6d31cd5038e0088023010e026c01c81c106ce07cc0228359088e028404192af29da1b4c23d826d185644dc3b140a18022021c04d803913fa008c05094bd04be179c5bb883e8143008c0718cf30142004401194ed2656477c136877508fe1ebc0f9833102e5038e00880870136027401c40a18022021c04d803900460284a5e910f19dd02860088087013600e401180a116ee33cc67790010a120134a76858304da091c3b1891f19d502860088087013600e44fe80231ea6309c0894011a052038c0a680110136018c08d9333081a06b46b4804921c223ac05041df8912122c9749218835b4b14008414d829a0994071414d81c6211c071840d0022046c2f3856b049e07141e280290092017c942826d0e4645fa08dd0290236026c0ef80e300220124011840d1ab607bc01c411b81c60994071809b108e00e2071d0290022008c206809b00c60534071884d1ac22f1c2739333028e36146a8862d05ce04f48cb8d9281c7004404d806303ce4ccc071840d01f6139c0a38d4b0046053402f85cf02364194020809b0359079e07180230136018c0418d5b0aba00448fb8767237a357a071c14d0022017c01181e701c606be31693af05de0b7408640e38022017c0a681e7035e103404d806301f6139c0a38239008a2ea42e781c106464efc08d80e3043601720f3c14d002206bc04d806309ce03ec022805f0046079c2e7811b20ca06b60e081ac83e3105c20a895c835b06b430741e7829a026c0318045091e008c2d081671ab2092429793b511d106be011809b00c615740088083225a357a0a6c011013600e407d805f078a11e4442414782621ca208dc8d3019b232c20d88ce802303340d7814d028e004404d825300c6044465785e709ce094ca4692eb109e142408d8cb4835f0334129814d081a026c0318011197a15741e380830a161f520a6c09b019a094c031814709ce0044011814d0bce088c247826b1c2e044c9df884f0a120b3c3338fd0829b033400883c707f1051e00880cd04a609ac0118baf022632c20a1c509066a0c0c0f840cda05200445c880cc8237199c09e8fd0819b026c1c58039272235b2008c01104a6033465b81e71776044e1118041049207049df814d202a403c37840ff84be20fa066c09b0022094c031809d108e32f443b81c10492008c65884e716d608e402085a1276a4caca7691df0eea09b423f87910f5e504465782f30c5a14241c78cb4813b0104111819507d201f47b280cd20f5004604e80112052026c01c80dda722360a008c09b205200e40089029197605bc23e8e9a80230fa40218dd900f6065431082392052123c01194c7002202cc05290c1035e179c12783f5109e10940e2842b09ea19d437394cb17861e7c1b940a58bf2140405b907f129d00460ca843707d2376404d90290072139c24780230022179c42785b10cce356425294750f1d004631094c7008601ec11c8f6b218217e42808011049602943e2875f038a089c1b2821e8023123c01181671ab2437c0089341017e01b414340a59e7a301a04ec09b00c613fc9888fd91a25008e0c8809b014a021c06e80ff013a103412f81130092179c01191f70ece1dc477e87150fb247bc7de4023813a03fc247819101360294043802301ba044c02f9449004e01242f3825f02ba046c16181091eea09c412d9345277e1bb460482248237223c7654113813a064404d80a5010e037412f802301fe123c2d085e703b251240ae858b022610ec08d802f0bce123ca46884f04b614240a18667079e18fc3ca87368237223c69441139a36228468a40a581fe02740c8840d013616840a3805f0092179c08d825304be008ca2489c302ba162c102802b23ee1d9c77e843b04a6179c2478f75291a09bc13887df04b609b428486670dda4d143d180a5259e3f440898ba6840b360c4508d8883df47dc3718766828f03fc247809d0bce051c1e3811b04a6097c0ec944906c1076612f85e70446)) (q (ReplayFast.packedGroup 6 0x285a071cd9701c635520d7c3c7035e536441b41af8446070a0a3c03f1e9a00fc00f808d1ea60cfa01bc453006d023601f801f00de023465d8caf01c712048f0408da48e023201fc03f003e00440d780e3028e4c446c74147a0523634923850b0bc2103c46f887c822309d42b8875f0a0a3cda071c01f007e06bc988801f007e004404d81470222354c6cc843b09ce0fcc3b68f312436038c6be4147807e007c0a385e1081e237c1f941af835e40a40088d8d1b1e32e402491090e1a1da47978868835f40a49998011197e139c0888caf06e232f43ae82b5067102de1f4840f1e0202dc46e40dd8baa07f201fc01f007e037400893111b1e4dc46c040dd807e007c98880dd00224dc40d6d3911b29067e1a58f8a807f007c01f819f1b1a3f64760419fa05200fc00f8147a722364a01fc01f007e051c8148d80828f40a40a3419d8baa20ea0a3c4e7007e007c04d8cb701f6360c2059197028e04f46a580e31ae900fe7ec803f003e32e484d8d8a807f40a401f417384a22d72091d35b0f1d00fe00f803f00fb4e4465d403f89ce007c01f80fb00fa02340d79391033e353a046c5e1081e0f14014808c80fb007c01f924701f6012427383c500524b7403e8052807f00440918d8f1a423b5401f8815232d048e81480a189ce00446ca8cbf02de47e2046c4591e1501f62868f2d07461c3200fc09b0016007c03e808d26e205ca046c01122c23b7a03ec01f011a01f4a4d408d811a007ca4d802722fe1c2c77e80fb25ba2344719408d803e0234050840f0bc24dc476092471d0e00b40ce920c81cb087c10040a180223b3476c8195086e474476f408d803e45847698c591a4901be20783b6803f220c00f808d00de02840b5812d081e026c2f080e50846061c40c88d9096223fc2be812281cb491c14886c31d050286037808d003e491c2f0840f013602848468e290baa2062050ce0b2466388424b8e2280df02349b8808d003e0284923812d00de463c8b0802d19fd02869239161014102de2ee84f4814b316467040a19c1a4644670408d803e00440468e27002201f468c918f005a0fe4744408d81123d4c0ca843707d2026c95b80111c5e474471a40898022458471a8d2700fb04b4037c027233e0222036c0111d221304690403980223164693401f807201b400f937107f1007e0368039053e4dc403780350136007c8b08ebe80df17842078571251e123c2f0840f006a02cc13a8f37042214142dc8537016e3f1c8918325043e253c83082a900de1d92036c039011a0fe41f4822300fa3d94036408d807200440468e8924661c5c77e80a111a23b0a050ce8909ce04ec292850d11ce16ac0a78ea6811b0a7c1f48dd9006a029416640398072491c008809b011a346462c88171d850236008809b035e023405088171a4102860468011013603ec38c8247102e3aba046c01109ce04ec62c8d0f048e16ac99b85090e3a28fc7988384807300e420780a101ca02341db8d1281cb026c072810f0337458468e410f8086007a072c10f01f6009c38c92dd047e091c12282750a41028601c85e109ce04ec050852518b233ec22d92330b561c5c38e8d071e62053c4f788331a2902862f0809b00d2316463180e5266e038c05040e58276139c20787170e3a3cc40728fff0a1216ac24b8efd0166014c9ad91e7029e0ff47e540e5886e112c22183d1093e11ec1a28ff70c6a0b7417686310452204a046c049004e406c9198fc51d064bdc39840398022026c01c804301ca007c04640e58022316406dd1611a4d023669091911d2100e674491911a3100de1f187790f1211da011c90f207e130200fd2f70e8246c40598151064a0392008c039006e036c046801f0022008c04d81c10336002c2e483670d19066e1f581c10492066c1b381870d92282423285cf1a2d066e2f48d1b02ba4c22046c1ad0072123c06d808c8073036c0e780370072347c0ee801e8073004401c8037003e036c0cd81cf236e345c0eed3191ee9073e04d8011007200dc00f80db033615dc2ae85cf0016344c7598fb719ba4d14683419b833606b601c801f108e036c01b949a8337007c06d8037002200e404380230aba02342e78eb31f6e066c66d8b7301eb0c840e0804500d24efc9dd83230442145c00b80f5214a14d20cdc01101b602342ae80390b9e3edc011809b01c63432090d19f21d103b6043813b03d5038e125831f24ae053c1fe94690476004c063401f803e036e01c8011004e53fc8bf40c7849602cc92b819b256a053c18f83fd091209c4a30936f04760bbc8fd403780be00dc00f408d8b9e007c0e08249008a01a401b80390046020c04681f7018e2e24026828f01b6481466f826d08f64054059908b282208942b980ed2995031e0fb899f0382011411080f51f5a0d640e7841b08c502362e7801f008a00dc0088039004616848c58509277e031c2498d09048e0232063c249008a462c0ee93b503823eb41ac84b70836031c485408d811a032677b8742806f027407180110136168401b8249276a092470b803703ba088c09085e7018e0322090c121045d038e04e857707f101ce09c82470cda3ec202acc490701007e02a8073003d02fe798938c80e7179c2b5824f291a213c30d931900e501e6131859a80ab02fc01180110072007c03c8391005a015205fc023003e01e42f388670aa2) (q (ReplayFast.packedGroup 6 0x7f488383f7084501f600f807d08320d1a03ec0a500fa0044052801f002a026c0c3803903ee13b40fec14f11f607f43f0890083fb1ad435788fd26ca23fa0b1c16300fb01f410f802482c7135c00881f709da0f040a78163045e04e41d088d911de12c47a584e902de07520b1cd531afa04546ca4039803e0054052809b030e07f401c85e30b264c0c00881f701c7053c27588f6807307f400a80a5002207dc04d818701c6058c1f58039083a03ec2008a051fae13840158ec882c7004482d8163040a23da071c1fd003e0054052801101c6219c79f814f09d61b120fec011014a00540fb809b030e07f41f588f083fb007c93e8011014a00540fb809b030e07f4478419780220054052801f03ee026c0c384ed03ea089c0cb41fd8022005405284d703ee026c0c3801f082a038c2768f3f029e0dd40b7414f83fa3672071c08d01c60a4401240a5803e52fc00f80a51f35048635c8565081e17649479001088e144c82284b50cfa036a052c01f029e010c35c809b002a061c0908565081e1764947821b014a13d41a282e10c0a439c34e86df214a182c47e88f3085e118447a421b803e053c20785d90aca07be80084ed01b6213a0cdc369109d065e0b388d8829f048400f812387d63c0a090c01f002a048480b814f04d23e6c2078565068a1764302866909ea0934873412183de007c20785d90aca005411c81211bb206542218a1f0d3a12341a84121803e07bc00a812102ce08e42b285d9081e00d4a3c928f068a1814873869d0d3e1234332842d23ae0364091906103c2165a090c1ef003e04841f4819b032d079e2ec85651e3a0dbc2cb41cf881e17642b280db0dd2099c91b40e381c6079c8db81ce8243007c0f78239002a007c20785d90aca19fc72b859704ce04820f7c01f081e15940f7801f081e176482841ef80aa0d120e7d1611c4506b62078565211a02841b48f9a82df073c47f86c111f905ae30d84fd0a4d053e2b2840f068a416c2558f9a8247103c2ec85650c0a439c36d8f9a814b05ac0b7838d014a38aa090c6690689036e50f86572469028620785d90aca28ac374859680ab121420785d90aca01542cb84a91f35015650f803b8d4a11bc1728f7a802b007c01d80148073004406d401b86021df200ac01b00aa00540509161002200e2050c0110142363a00ac015003e026c887810e8147004465f909b1b29015602a8015003e006c00894bd1bb20654289851900fa02cc203804d22c2325c64a8ed51d2e429409d802d064e463203ec011035a363a02ac01f002a443c8e540158036005403e801100aa028c7618ec9100a3462051c01101464ccc40f8ed481470044693880b1a4101f63a081690022006c00a801f00aa0f0c200807d1d92426c68c407d802200bc8b094891a4d01560088cbf1b0e207c6ca40258022009200ac01500360044046805504363b0a02ac01b002246dc012d1611da9005604d8487002a0cac05981510e8200d475c89b31892205c8a94015890e007c04d802507ee02cc0a891b10e8200d475c88110ca226cc624844105de03bc06880151a1a0d5c60b4025890e0d1c00f401b803600ec00f401b8036007c2b2840f068a11ec0518121027a405c02a80250aca103c2ec928f18b22e2c330935b1e3a1c5c2c34025803e1594207834508f6028c090801b027a405c02a84e70bb24a3c65d8bc10cc2165c333935b0e161e3c78584a5004a42f202ac01f232e015403e41218146006c00f8565081e0d14243847b0bb24a3c80b91e118fa362c68e8661004e3c7411f81208147007c2b2840f068a11ec00d80a3272204f424381230e66103c2ec85651f363f2427a935b0db61c5c51594f11d09048e00f9391027a103c2ec85651b06048c802405582de139c8e8849700aa483439d800108be1e92051c01f0aca103c1a28487003645846c58ebf02724964513871680ab102c2ec8efd0f06028c268826d0d2e0df200dc01f0076007c2b2840f068a121c2ec928f0136006c021901705c219842cb805500a619fc11c405588f6478200dc14f003e15942078345090e015400d80531f3613d4a62823f046e50e40f7423799764ccc6c1401b80aa053c00f8565081e0d14243801b1f36066e2eb84f48037102c0cd91d100364faa0cdccb5266635d202ac01f0aca103c1a284870bb2026c01a80552722053e00f8565081e0d14243847b0bb2053c80b819b046e009c9c1917e829f007c2b2840f068a121c147814f1a3a014c6c58ebf04de08e20a7c01f0aca103c1a28487051e1224245809b050e053ca348565081e176494781f504c652ac23792370c3647aa147c01f0aca103c1a284870bb2026c01a916100ab015402942879a12207c750426fa98a19fc11f8703252908e627a8f9a846f47846c5422f9c3a014c3d38ea6844f089c098813b1aa5089e5398d8e843f46dc10dc01127223b2201cc0391da9081627084e71da907f671e8ee30f4e3b420fbc16b02de38d20f7cc591a2901560a7831f00aa4dba0f3d1611c550776a608e2280ab053c059857124ae0e6402a41cf91ee106c47d41af88ae03a41bb40e3a2c2353a01fc61f01a9007e814803f003e023600891611b2900fe01f849101c602320a3c63d039d038e01f85e1081e051c00f809b211a0edc0c3838d035e038c31e81cf05ce364c08a8d50839f142c2ea8a1b1e7e) (ReplayFast.packedGroup 6 0x361c6cc81471b1e05c605b801107e605be3b3877302c71f246ca4147816e00540088c311aa61b4c6ca4143802a49141fa8e7e807f02dc00a8011007e13bc279841b028e220c0a1403f802a13cc277803f028d053e4048ede807f02dc008809b00163b2401f80a31a3100fe00880b70136002c7688ecd007e4cf4a79403f802202dc04d801500163b2476684ef1d86105401f4147816e00446c78d871b3236546ce866b100d050e761863912e23b42073c5ff0ca6439a02ecf0309e617642b2840f227e11bc27780db00ba079c2f890e70a6e0b9491a405d8aca176420784ef09e644fc06d8f1d08de14141f4834b0286435482483d30cca0dac307821101a2039c02e414389e6103c2ec856501b63ffa08dc22b0e920b1207ac40f0bb202862b280f480eb318c1f584f309de17642b2840f251e01d420785d90aca02843748f1d04c6046a090c40f0bb215942e082ad25b5046e2f890e7142248d207aca1f0cae09e2071d3851e7e4b1a06fc0df0be6422206fc04502120ecc12e944702b20b2c38786590d16427c22593de818f13bc3e540b7802a02963d585e1081e15c413a8f371fa614143a4823c8147012463387750efa40f438a872d1f8a3ef489d823f23dd022626f9056807f005408284d9011218f42ea866b014600fc59a40a3802a132c79f819d05ed00fe5ae869106961a2c0ac92ad007d022626c847d002a53ac18b90dc80fb53c479982f480cf148c3a6403b82fa0052014c7c923b2476a012c1050082056437682cb0c5e51e406a8a29002e45f430e8171074e4f14a7c401f82b2498a00ac011002a0094014803b003e09946b1401f802a0094008806719ea007c733803b005230cc61a809b0bce010c07f8e4921ee159c09a80c703e5019e00a801f0022009401d8029297a39240ca84371cce39b42d886eb1ca900ee0088015004a397c01d90291ac500ee0178015003e00440128e67101239b2014d029002a00440128e711ac6220c72f8011002a00946b1801f186a00a467a80231c92101c01d908b04da0a0c1238e551f1203d201dc0150022009467a801f1cce020c2ad912d1cd900a60088015004a007c7338dd907d2065401485e91e7e39d4272863d0cd62b9c57e8419033d00a600a8011004a013421b801f1cce020c210842509ae39b4215847d08a61f240ff86830eea15e4251402580520094132803b005217642b28025081e007c00a806727064c7a033c9fd230a15942ec928f1aae390c013935b0e2e1a1c7e28661047e3c7202ac259039100ee0148565081e17649478055004a00545ba803b070619840448cf0807700940148f5b081e17647e9948d00ce197401d406780aa00540128029230a33a4658801f19de15940fa8cf119d621743e440298f6200a2032d30f15f900a62b88055081e00540148d6119e6178492387cf00c900a600a840f003e019c0148023248e390c2f08f37022214b471f813f21ad00a60338015004a3d6c23d8571081e020c5d58407248e355c01482190a1a4c7c531870d0e261c2c3bf87051dfa1dcc9ad855f0ac23c1492e83e50b9a0e1c22884550a6207e42ac4067802a01542b8840f003e33bc658924719d2091428692330e3e1c5c3da935b0b9a17742c4866b19ed015600f80b7004b103c03383510bb200540128c21184652344278f3709fa186c973805503e5019e00a80251cba019c3d88d5a80cf0054033802519da008c9238e4080cf019c01280152622356c72e85e1081e007c72c8e5b09b211f408887f91c99009601280678bb2103c13a824f1e6e141417c40258f62028c207801f002a026c2f092471fa601f400580251e6e355c397869707e632c429680310ede1d9c3b8804904321c143c1871500ce155423484711abe102c91740a3881e0054051905b04ae0d44095825308f61cbc00f8015014a10ec19983c90eda3cc424f84d709ca35e4739901d0011029600f80151cca390c8d28e628147103c00a809b0bc2491c0058f371aae35842968f2f28e61d9a046c1df06e901f66b0800b1cb9009672c800b1ab9007e7a6801f002a0044736801f002a00440468e5f1ac601f467a8027004902362058011002a007c6b1807d19ea009c04d877726f2061453187250e4e08fc10a87691cf6071c72485c90082050a03ec011002a007c7368011002a007c03e8f531cbd01f60088015186630d43e487750ed23f7c0898e48804b27fc36980f703e6010c22387cc803f00544fe801f004a01f4051806f081e1784046856503de0482046c01503e6046c00a85e1081e27f404680a5048e044402940a5a002101c6158fc512061c5c722877307be145c92e844f0b95028e00a8cf100de023600a80898da607ca02ac01500a901f67a9801e8073121c1a2401f8072007a02ac6d31cb500e6207908d00aa0d42012c06f002a07cc3698d5e803f01bc207801503e6026c2f0908d0846135c00f800b1cb61b24107401f8136061c00a8d611ab635946af80df028d005600f802504ca00540528039011200e405280a28073009400a80a507d2004404d818700710096814802507fa0fd400f8015014a00440fb809b030e179c0ea8423032e135c0b184f51e7e053c254816e807307dc4784025a052007c00a80a5002207dc04d818700fa00942f180e2804b0044052801f002a026c0c3803900fa07dc046821f004a))))) (q (q (q (ReplayFast.packedGroup 6 0x20e2064c2450a1a032404740b789020d32051c43b0dd5026e28e808b80820a1402c82808113103c2f08fd31e6e15c413a806f01063bbc7f794990a6d020e2f0840f022101d622183d880db1594947866080cf01d479140498c46035a01dc08703d603b41a0402982760d0200acf1d02d626d2008c25f03bd003601d804900be003401480b7002a00442f3810900ce03fc37c8e1900da028c74b8ee321ee18f427281351282257c71a856b291a1054330406d801a179c00a81090052019c07f804d0092017c05b801100da42ec76a4067802202dc024800d0bce00ec0518c968093003401480b7002a179c0248dd907d24c34a268e190d9d012600a8029001a179c026810900921ae401d80b700222e6469386f91a06348426c847d29d643746978ce502d21a3c0a288491ec2343c2898263243101367a989ec809300344238028807700ec05b8011002a3d64006802917962f34021804900be179c07f8d9501121be422994eb0ef236746a98789137e203c4e640498052003405b801500223d645e68bcb0046363a01dc029001a02dc00a80111eb232fc1f48195031610ac9c28d9508a6075c6ce4029816e004401d8049005200342f380a31d9100ee0148049004e00ec8fb87710e2a440c10a87671dfa50e411f87c1027e003400a85e718ba014c0a082a48093003405b8015002201240ab8d86809300ec01491f70eda3cc43b3800d016e005400885e71eb236544288066807700a402f800d016e0054008803b0bb63b0a01dc049007600a402f800d016e005400891250bb63a42024c015001a179c014803b00be02dc008825f0bb63b0ca248edd0b16057432f86bb008206cc0d583b3029a47149d1403b8076003405b80150022026c7ac818f1b1d00ee014805f001a02dc00a801104d2176c6c74029816e004401d8d190052348405b80151eb2004465f802f1012349a01fc66729bd00a600a8029001a026c0c7403b802a00a400680b70022026c0c7803b007e053c00a800d0bce02dc008802f08763f843b387711dfa1c84203804d10123a5ca788053076613249c794f8807f00a400a8f59016e00446c38d71101a365201dc029016e00447488ed51d8609843e44029816e00547ac8011005232fc68c802f001a176c69388091a4100a600a800d016e00442f381d92896219c27884371956325c31e802880471ae4223900102b614ec218400d807e02dc00880231b32022c69580270092327c6518ca10076003400a80831dbe319c4ff86d30eea1df407b80fd01f238e40218fdb0f221c54396945b21423b6488193792276189421b84d908fa07fc0fd816902ea212424e864f05a613dc2b14023828600ec05b80150022051c06981631daa325c0118e9701be014c1238671027e3f1481590d70e3e15142a0909c81bf511c1a180de82c7010c0b1847d09b2009c2058011016e003404187c908a627fc89691650eea1de43be80fd01f2157c2b08175207a1e443d087151f8a133478b857b0c56085c2dd849c82c7004405b8027002a1f2436989ff01461de471780f70bd21e2485081031db9034e01d81430116051c0088015016e010c04d84ef1f5a111c800815b1fb627b40d7821d082e484c1b685e90c8a3e1c82a80d308da0ecc38c81b902fe08fc12294e11ee63a7a0a3c03b0116050c00a80b700222e6469387c90eea1e443d781471a4211f426c94eb05ea33940858d0e828f2e6408484ef200227b410e87cb0a1217343338d03048a16220a1c0b70022005401d808b197e01240a18d8f028e35f433880b70116004465f803b00862f2c5e680151b2a11f426c808922ca0c743ba81691aa61e4485980b3028a127421b8fff2346475c0db4147816e022c0088cbf002a00ec02481431b1e2f346ca94eb0216354a0a1c043197e2f2c5e684ef088e056c4f681af043a1f2c2f493651ae2367423680dc820710dc4e6408b811600ec1f48015016e00440818ca31db23b7c07084d9063a38e2081c011002a02dc01d808b02120fa4a268195085637640a1869106f6041404c933d02063dac23382e907561a8426b80e120920d1420c94df1b3a3b747718e9f001211f403e4143802a00ec08483e906f6041443c810281173d4c01d4089816e00440b1403b807600fe7ac8014807702240a18011016e00fc045803b1a323b0c76680b700223b2405b8011009200540138c7709b211f416187f91c4e042c753403b8cce02dc008803b028d050e0a18011016e022c0c241479db2201c76f408b811200fc05b8011028e220c7668d19002202dc203802718ea0054277815b0aa640f4487808b1d1208fc12382131d4e3b44322830a828f005400880b7028631dc27841439106022605b80110112363c6c381711b31022605b80111b32004405b801509de2f34319816e807f00fc0a18147011218e20c2cec3029f3b2405b80150022136423e94eb21ba20947134089816e00442f48ed10c7a0224761866b09ca2cec7e18f3f1e8e2ccc59685411489022600880b71da231dc00a92a30c664e141f580891d91051e0a3803f016e0044017814f0076051a0b7c0b7002232fc6c3816f1e75050e05b81471106004476681431d86026c37f8ec9016e005400884d908fa53ac3e38e270eea21143c882f51d4d053e0c2814f1db1061605b8015002230c471c86d31dbd051e01f80b70022) (ReplayFast.packedGroup 6 0x40f40c2809b19d653c467441e583be33cc2f182fd0822108c26b847d005e10ec935813f02fe33aa0a6c2fd082205320efccf108fa02043f941cfa28213320e4cf33271906b6a6281cf1e39063e26c818e83270204957418f831e103c20884e507ee0964161902900020204a26819304c2002c13483e904de009c957872b103611fc10d80531f120c920c9c18f0822139412c840f02e9063e20884d909ce0a020b1c5e10551037e34c80de81e7349474a8e1b1dbd03a66a88d93197a366c7d38d9881b32f445e1814116d5030665a82e71afa496c6ba40a18a1237641d3406388060722028d2290d520e6c0574037807a3482018c53708dd009623f92ae803713842758258800f0cd408a8268800300dc2f4802505ea001c1a3803105c2006c169800108fa114c17280450b9e14bc8ba877527e222dc44c850506b100de01282f5080a00c41708007068e0bbc27282d3000211f4229869905ca0f9c26682f30f060fa40c7403180620bd4207801b03ce0bb401b85d90382095475483510fbe077c75e80c0806f00c417a85d9081e006c0f382ed006e095475483510a360d2c78e81df1d7a0d7c34281e90a2a4ba415c842d01b100de2b285d9246e07942cb40318062079c176801b02260fac0f382ed0036179c07f403183ce0bb400d800702260bcc1a3912f05ca48c48fb4007891e001c2f0803105e6012c2079051248a108c177837705a6135c31e80fb080600da027cae101d250b41ac403185a6114c207801b0bc2423411182ef099618f40188b21148617542a582e101422c62018c0e908ba03cc8474025a48e006e01882f505a60094172824d26e20bcc00d8c6680630b4c229802505ca09342d080630a5e224423e82f30e56386c1f382e101f60bbc37c8376804b00941e3824d068e018c17a840f0bc2423417782d30a1e114c01881ad05c100c62bb85d50a4a2c5c99d882c80030004031402580020b4a003c06305e9000621d84d908fa07ac1be8453078a00141e5802500020ddc3e38c690ef2064c3c48474800b114c201843b09b211f43b3876d0ee61e0c3c48f310f8e0f8426284cd08e611d424e8005000e013c02883890c9a183417d937b08521d4427d85ea804b4fec179843b09b20f14229840308fa123c1e383cb006209340b180250eb20cca0b1c3c703ce0bb40f1816302d20934267803123e61e721e2c47d103a49aa1e0c62112210c16209827304ee3c34057801906090ede2ef827f082641c40578e5100b2060c493400d801a20f21d3c00d10010e8e0068510873300342a64391801a109a1c7c00d0ca90e360068bd2871700345eb4387801a2fd21c2c00d17ed0e0e0068bea870300345f1437d801a2e8a1bbc00d1a650dc60068bf086df00346d7436b801a33421b4c00d19a50d960068de686c300346d3435b801a377a1abc00d1b750d1e0068d3a868700345f44341801a2f9a19fc00d1bad0ce60068da2866b00346d24333801a34c2198c00d1b590cbe0068cc2864f00346d04325801a36a2191c00d1ba10c860068ccc863b00346644317801a2dba189c00d1b850c2e0068dc08603003466342fd801a331217cc00d1b7d0bde0068db485eb00346a042f3801a32b2177c00d1a850bb60068ba485d700346f542e5801a34e2170c00d1a7d0b4e0068d3c858700346f742ad801a37da152c00d1b790a7e0068de8852700346e74291801a36ca147c00d1b6d0a1e0068de2850b00346f04283801a332a140c00d1b7109be0068cce84d300346ee4265801a3792130c00d1bd909660068df084af00346f9424d801a34d211ec00d1b9508ee0068dc8847300346d84237801a3732118c00d1b8908be0068df4844f003466a421f801a376a10dc00d1b8d085e0068b6c842b00345f74211801a2f6a107c00d17f908160068bf283fb00345ee41fb801a2ffa0fcc00d17d907de0068bd883df00345f241eb801a2e7a0f3c00d1741075e0068bfa81a3005c00780d083670204047840308a6136423e87170e3a1e0c9bd8f31098a13342af8561217e4e04250838908721a6a071c65b164500f6006803d23c6038c8f1800d0b4214bc44a8de481c7376c9888d3b001a00f48f18de522ea1dd43b48fdf038e39e427c403d801a00f465c8ccd03664e5c68f841104ee168429c852f00c2344c0ed8d230c7a038c59880911e7e33f42868b2681c7348c26f8d1c807b00340d98ccd08221684a4981db083e272c69183eb1e923d7c071852f0c7a0a7401e8b3115921b2c5ac41b3801a34742298ccd08221ff40eb8d1f04ee168429c852f0b9e06cc8b841d98a7214bc4a841d7801a33340eb80191b55075e0068f11199905363ce87b7224e4b640a641c988a64c1c3e341b988362b8a0dbc4e108a6470c58781b388362c6a0cfc5a109c61b1a0cec55d0b9e18020cbc3ed0ad6213c303823a82e33d3c0b8418f8f1e1eb491683d712b5062e2e88872830b178c0bfc56b04b24d4a0bac24f0bce213ca46861b07b6267c2f2414d8aba05320b8c50b286d05be1358c6a80eb010c03a90c682d73c8c0be8d2a82c70cbc0df41579f5a105442b410f8462043a0a7c0431ffe0b848ea414d8ba216d2019c2710065051e2f782ea828721ec02941418aba173c4dd40fda61a26ac51c40f98bce1322076c5692711037e48e89d4819300b406440d78ef21e843c340d3827e)) (q (ReplayFast.packedGroup 6 0x1a3c01b82530136067c2b5819a84a7004c2ed418ba05200040189029082232fc9cb85e704ee135c29c90290a5e32ec3fe818b08a6209c2d48273152d09362088223a26a3c320f5c037002653520f3cd2717262e5c8148cbf09de001401b41df88fa00bc31f926c824713b433e8222806300c409141d988220d120eac7fb08561d820a7c4531199052e005835a81870dbc19884e50c7a030a099ccbd1ade386c6cc411b946621543494103844e09bc34c836881db136493640a984b2040c0548ee104b210448148d970102046c76b80ed068a11ec9578ee30bc209fc057839d0b8d046e8148d9701523b8408d8e9923221cac73793591dc5046e8148d9701523b840308ecb2002142412c84110ffa012c64d8c9907be171428b85cb00123b8c1238582815309640548103a3c634a2054c0a9297e365a054c0a91cde0964208802725a23c2c76b870d078640f499a8e36815302a412c40ed81da09642088277091e13d4737842309ce178429c89251dc503b612c81331dc615ac97e8ee10eea1cac81e8e9901da094c6cb40ed8096156c040811b07ee483c737813301da4abc29785cf08fe1844431810282670fdc13b828d0bc209fc2b7856d0d4a14dc2e1411ba25a0962081d12d1c6d03b6040912d1dc501e62f3807881af0fa4143805d8db21d9c3b9917504b1016e02d8caf0fa20cba02dc05d00b6027c197841103aa0184671405d87d6016e197805d19ce1044275805b0bc2339406a8ce080b70cbc02e8ce70c7a016c67185d5082209dc67087fd08a6035c590827f1e963d1c154405b80b60176197841116e62dc402e82770bd233843fe80ed01fe338a076c32f060a035e6728539018b173c413405d865e10445b98b71032209dc3fe8ce108a601740ec8ce480bb09fc0f5405b99ce0cbc0188ce500b6338434c84d703bd016e9cb832e80ab059c3f4403186ba10440f38013815209bc009803100aa0fd4207836900b60c84277814b1862485c8b18f870856114ca50822680b700c402a8453031e103c1b483f50802004c859816901ae45d202ac031062e085c009932307fa11ec24391d5064201542ec85970cce017426c814f085610dc229849d16222c343c985490d990156018801326460da40f4848706420ff418b82170d72053c21b9167027e015418e403188224c8c5128411002605e48138199001e00c402d85390bce03b40c88489018a401c4fe884281db2e745cc85d3104d03161fe841102f202bc78d83d10dba08ac2cc40318bb20d7407a921902361b72009c0ed002600c400980ed08222894062824d006e18fc09985e72926135c0818d2f22ce45d421b8775220240f4a788d04820711f424d868f0f1e1e4c3c1878504fa340c081910084fb102434c8453099904ce004828b1a1d004e0768411144a4bec2ec865b00262e745cc84df03c9004e076841125f617644e5807109de04cc13e83fd090a120c8e990070026141c88d92a284fb10442c684b48267111421f83c11afe0d52076c1e9018a0c7419781330bce03b4190828304fa0da2141c1e9230a1eac180868f044d09f626c81e90806120404091750b1e1dd2076c5e703d20c5c2779359248a16f41fb83010482219c12782270b164ae450a40c5821209f406283170642179c076853a818b031498d803c84fb0a0c062827c806300c41ae40c588221ff451280c504c60ecc2f382ab1a5e196c7a384530c7a2aec59086bd164909f61b485e106f2098c3d5827d1e3a15943528a20850711f4204828303d2098c2f380810c7e13644a682d08517136406a428384e603e2071c45301c5079634c85cd03c90936a5f8cbf144a52fc660816d89be035634c818a806318142ec8a25051600c204fc283049a346404f837f013e0b841268d1905062e145c180d501364bec1468663051602b61d881591dd602b427981bc81ab345406a8cdd090205b468a824d1a320a0c838804718d1035604f824d056a346204fc283049a027c68c40ad876210440ac8eeb058e06f406a80d11e8a02b4956940085c309342f08d1885a710447f942958d320792126c3eb0b420a0c208824d08410a260b480ab008e07fa054c5e7015109364e5937c844712e411f92a5285e1c6c1fe876b0a7a165a0f4d4bf05e5026e0a68cf103d233d417e84110136108c2f18cf70d32137c111409b829a33c40f48cf505fa1044126869919ee0d4c677809b297e32c2126c4d7044707a467a8cf105fa077e208818b8812114c29791750ef61de43de87a1099a134c1f78169241216da0a6ccf3031605340f48cf519de077c6588cf10446387c7af84370256459a111ccf108fa07a467a855d081233b4285843b0fce26620a6c18b19de33cc0a6841b19e211f40f48cf50aba10242e787f7210905360c58cf303d233d467782fd0822108c678847d0aba102426c87ef0efe05342f48cf6831707a467a8cf319e20bf4208824d0316088c211418b83d233d4678841b09da062c67b424d99e207a467a82fd082249ec276829519ed088e4e587fd212107ae2088e511dea02bc8cc816282e71aac33585d50c7a19040b941e985fa10441a881e7851241c4057801900b226449418188800b001485641df83be33c20f2c963128a106c4bc41df8b42123c17e8411013633dc32d869909b613d44b1409b83be33cc17e8b7716ea079467691750eea) (q (ReplayFast.packedGroup 6 0x16c29785cf011634a433580131a5218f4008408b8b9e17a44b64013800634a433584e50c7a01fc20d801280ff2ccc9b28b3080b7011400a841104ee168429c803d000640a402d88770ffa136441380d50bd2330202dc081002a00f423e855d008a10449f8879d09b20a242624015808a09cc045805b008a40a400a809b0bc23bd4007805900fe32fc6978d2700c2138c22e809f08a618f44ed8b1308362b8203fc045002a026c02d85e113963bd4007808b00fe018404f89db016234a429784eb0c7a02f657a841b166102c6022801501363bd402c805b0bc210444e5845d015e17342978453036e2b72050c1b9294101fe20890291976330427180d4802b022c02d85cd008a40a403f84111dea02bc007804700b202842ae8015197626e466040158142016c2f0808b008a104432d827709de272c038817d013e276c22e8015171a34a42978fab0c7a0ee498a8b5a802b528c00a848119cd0286277805b0bc20114208808b205232fc6978d2702d6027c4ed845d1225022ea59804480b701148148411296609dc02d8cbb1a52018404f806b1a4e14e42ea863d0a5e2d4c7be8f471e7e02445518a4d1682074467f405b808a104413b94b300b61ff4035853901163d1c7a58fc08117031424a8d2e80d71044211806904ee52cc13f9071061202bc007890923063dec803405b808a52cc18d9029008a027c0308cc1082232fc34c85d10ffa038a022c26f008a1364190826f0116011402d87ab09c2026a02dd02900020da42ae85cf00b644ac180405b86d2011404585e904de000c27089d1029a09b47279244808b40a4000800300b602c403583210ce20c74125808b076a199c2f49029000209bc04183690b9e0284279809b02760324180804503824ed41ac882681431bdc05f86fa80d702f40588667011617a48148001010209bc276806b013e02241b4855d0812173c3a787b502060c74123874314f609240504103811617a404484ed076a092c99886f7017f0c0c42f40bd8162199c045826f08fa1204190832f09da01ac24c8447013d02c6045826f017a02c423e848106420cbc2768856816340a40008317000602c405f8321027604fc31f814d02160c7205fc08b0bd240a4000808104de13b404483690aba10242e78b370d021d3c18e87b5048e1612058c0bd011617a48148001010209bc10b831701620c84276808906d2157420485cf01922cdc4f283010966488c3a740b1a0520004040826f09421e3c058802d27f20e4418040b1a05243bc000408b844e09bc045832109b619ac23e90290002000c31e80b10f2e126c2509431063a18fc0a4814c8163089c137808b0642136c33585d50f1a1b5434b810304ea15c42f0834e8117089c8148001010209bc045832f0902137c058935906d2040c2ae840908a6073a058c32f04de40a4000809b0162457a05ec06b013d022e81480010006016c113808b0147215c20d8fac81171754137800300d6027c045814d26b213bc2998368811706440ab810e80d740a400080030015016e005809e80632224597401581024814697401382e62d543098b5280232bd49b28af68007004c87880131d5209540e08217062e179c42791390082186c32c851525d2000c1fa8011057210b428d819725ad000e001809b0bce44e4284884f0cce00c4009852b108e027c12a856b06d209bc0f48015068a48fc11381c7030a3a043b6838f017e0c82018c0130b4200c41c8401580260e5c7544013802a236c1804003802a000c18080130b420e42009c003002605d411340138006016c00a830100261aac2ed825a800700c40f5808b0026027c247805b002a40a49ce80a3197632cc657813700d603b43c780031df2047c08c40a3a73a123c5128013013e016c30b80a31a52338421d818c814700bc076408b8822004c04f902902f206640a2936f016651ec0578127001e01641c982090c4e2dac5b280051719016e00a9029011632ec1378cff17162e34009805b0822099c054809f0b7e3474165843b09ca235467081790332049488c89a3249d022e04584ef02c1022e009809f002a022c67e8b7d16f240a40028cb28117004c04f82670146022c2ec8565081e00c49478f1d1e4607a410b8321011a135c0ef408b8146016c3428f870116016c00985e720da190c1b1810327160da2045c05b044e1044051801301161644a4383748117016c1138b9d1736022a051c5e70fbd016e00a8a25074a0c0200ac0150bc6016c46d817f06390056814801511b6000200ac8db044e005413785a100b60c742f3826309a9005602d81cb0146026c009809f002a00c40f39396802b0c741b48263136a005409040a3805a028c02d88db063a0c84113836904c626d4333879902763f8c13740a391b6016c2a8831c80b7062c12088db0336178c05187ab013604e4157809f04de016c09c840f0aca085c03680390b2e0c8433381c929e1028e46d818b048200b413780a3013604e41378f9306d1028e0cd818b0482004c04f850f014600dc279867d017a4a8a0cdc8db0316089c0cd840f04de1a3c01b819f04a6026a0cfc19b081e062c46d822704de1a3c01b810307ea0cac0c881390742067c32891b102a20b6c1cb873f13a9067e137805ba2be016a0cdc8db044e062c0cd819f01120c820cfc68f04dd066e46d822706d2174c0c585e704de) (ReplayFast.packedGroup 6 0x17843d5822f0096319c1a680630ef2156c34b8789143e44544e6400b80ca0d5c02d806506ae04ec005819526e210dc12b916704c101960058043091e02ec1f481951bb24dc4068844b00f60274152852f0b9e2b9457985e908320be406b8f3f04a218f4032409d801602ec6ec804307d24dc403d81950896110c21b80690276027416685f9017d00b61cc8331005a091437240bf80be115c37e894f05ae191c77380e307320b0c5fc80be81c7459c06483a28177000c96880bb000608e412289028017052c07181cb00160fe4006804c81c7018417b8313005a091409d81ef068603240d98268818740a406140dd9f8a000a06bc3570cd60be2041c5d9081e50ac7e9824f010601b418a40d384ea29d47e940d189ae063c20f40cb86e2081430540c58d763e1c9f783368187002c00040bba48e013202bc1f70422015c17b400785ee001c149409f84f2537a045c7c1026a0c941c6838b000900a601487c080ef04b409c833880af0014140404f825a0d8201ec035040e082c02b8077007a000405d905a807b00f40ca8057040e400c17b820b0e120cd4096915f04d100f6103820b00ae00d40658076804700f414f401b80ba18f4a5f80010046179c161808b08a6137c04f917700360cc489c803507863cfc20a804e8037006c0c8805d0c7a52fc00085e70186008c161845324e23c8c19883f705464ae42158b12818714bc2e98b2f1f862cd202ed4bf00020174156408ba97e0004061802f0bce1c04277924501160fdc3ba92b9018a035c15640c589de179c31e80c5058614bc2e9852b16a503168ba820f0c65027e152828105f245d434c8775013e1da47ef823881870d4c33e84ed1d020fd411f942e8173179c0018027007e4b1403a81fd0b7a08e2058c3f5096a0f44274409f84be05742c5938a811740f43b481c71fc2142421b90f9244e41d203cc02700eb4bf48698f0a809b013402280032052000401f80750436009c40d80530b9e1574040804b240a14bc23f861121920c9203ad02900020114472803e809b00fc23e80450aba40a4000800301020d32023c15907660974165870f288e084c2bf4045807e0114023804d0bce098c03a856b030a49d4295948d0d6e01e41f583d101160c7c93f80b923a648fc0fd408b80ea0114023804d0bce14ac1f587c3030a15ac95c8263038a1adc01f90290002027c1d98c5d045249e40458fa303761054991409f891e13d4014923f0186457c17c408b808a01342b58079091e12342198075291a0fac1e883d50f86098c0e2822924f247a203ac045009a179c001803f20520004023856b030a49d442780790cce130c0fd847d004e13643708075050d013600190290002009c01f809f009a4aa4185404da0520004001803f013e0134022817501150136026920f29e208e204fc08b008a178c023847d000640a40008027091e15ac42382551246027c1c0829302ea146c1c7818f12b1027e2f182550ad6248c3ef866708fa009c09f8175013e146c0c790ee813f11f41c184dd03f9022e02290290002123c01f80030116002404f825b046d027e02694f08117000c023803f08fa0f9a035c5a300c5011e023804480b74b440014047a052000401f800325fa1dd43b490ad04d2211c001803f20520004968828125fa1dd481e85e7040a086c70d94f101ee014c13183b301f2056462e820304e206d4114810b253501160019029007e011411d804704c10136a7e8716808f11f400084d9009653041f3806306ae08bc34b82490bd20ef4279853e808b00fc9628002807f008c019d0290001008e001802700460a948d682c2804700cc14f803f0bb6083c0eb8022807f00cc14f84ef041e075c001825700160a140258f63009a087422387cb0b3a17a49b2823d08da037415640338006009c040820f03ae00fc12b92d1054a0b0c23e84d901a60cfc1d9912d22ca156c0b4824b0066071496a403f800600fc19f813f0bce009c04082c308fa13642018c6710521dd201fc5e70006009c1318045050a47dc21d87710e42483c152944907663174161858b055a3d1c01f8a22808b098c2f380810006011407c83b318ba0b0c101847d09b20d348b2840318ce156c0b4877513e6253493c9428808b4b441524037804e3c2a00ac47d01d9004634c89a68007000c008836b002a347c01b8d2b296634b4208816d1a4900de20885e100d6525a00ac011000634940018011002a34ac001801106d6104413f80af02d241c402385e10846135c21e84c4802b000c008840908fa40a465e836b0102004c2ad908480271044786801904e602bc0ec875f27710046022801500220c6c01b40118026004402d808b013e02c45cb8b93073202fe122802d036502c618d8044813f00440098045000640a465f809f0a52053204fc045082209fc057816920e2011c15d409b8032034408e9142811701142088277205204ac0458b6b16d232fc13f9071015e016404f809b027a04c465a8caf208e0ebc16381631f52034204fc5290089022e0228003027618fc0a6852917320b7a02dc011008a000c045805b027604fc31f814d02fa14a404f8b990c5a343a045c011205221d202dc01308fa00440228411010209cca3e9247049208342ad8b9903da12ec9bd85e901361e3c8118d2e80270044022831b1a4d00460228015082209dc2d0803d0a72)))) (q (q (ReplayFast.packedGroup 6 0x262c2a389ac807f00fc4c48543131900fe2a2854f135d00f60008f1b082200e401091e306da527c3c08001125a415201ac00102f2104427a8422806700042088f0d000205e4208827723c6029c942803109ea08b401c4031a9260002016c00102f210448f1802d1e36108c1e8900109e900be7888000805b0d8c000401188a60042011c001082209ec0c180ae8043236c000401d80021044430401b8002024c4a480968017000413f81628013397c0308e70800f000420985e10845000600385e700620f1c00394bf0002002ca1c87c1047e04fc0048003009a4fec0d680528013001ca5f8001003600c4005808b00120f1c01a81050566514c0df81e328b645f400e817b02ee0c0c072400b8036002401883c704ca008414f802300be51240054021803600c41e38007081e019a00dc0310012001ca5f800100420a3c00d802d005e3194118402f801200c41e38007297e00041c782630359008601883c7000e52fc00091b700ad006e0048007297e000414f8079004500260198009084a13b40038f03007a00c400d805d0a5e174c07e8af280130114277803300620f1c1f5804f054600bc02a8021007e002401e80070c7a016c25892370b3e06c400d405b806a06bc4714055800e059415f402f806600c40278007297e000401781650d12527c4ab402f847e0114277803300620f1c1f5804f0546105426b803f000e52fc000802f0042023c38b8055055e016c12f832680b7008411f8031000e52fc00082af24e2097c10d40558ee600cc0038031050207cc8ba8481283a006c2ad80548043001ca5f800100ee0084148404f808a10542538006808b00c4019803f007a001c7cd80c500b900fe00394bf0246000201ec03300620f1c00394bf000200f41f58123106100f60198007084a108427683f7257100c600385e7007a001c022803f050a00c4277815b04d245d43bc8789248a0fd483a9163086e27341434031807a011401f82f7007a011401f82850a5e001ca5f800104d2114ca6084e122ee000c19a80310e820f0c8e18add082a42a201fc007297e00047a9803f09de02e201fcfad000e00fc0588422807f001c80085131ea600fc001804f0d7219dc33e86891c32016c23d8483208a032c1f381fa80b7215c7b180c50011011601e8007081e159494780450d724004289804f0e71002612c836f05f20454004404f888e3d4c02182bd056e0b8c16a8b57254e0432022c40f007a011492282f709c209a2022c40f000e00f42b28039066a09a400394bf0002114c8bb924505ed00f60198045009e087c01e8007297e00042b2840f04d2112402a878f00b648dc0d686671e3e0a4a02dc033008a103c0038565009e087c01e8269089201543c7840308a652fc000823f00b61de43d084c5099a05a434b82c5143e165c333822b09424ea4095936f0669016e20780070aca00f4134844900aa1c5ca5f800107521f1a02ac40308a61dcc3c183ff0ce5013e00394bf00024d1c001804f04ca530402d404f809e001ca5f8001268e000c0138565081e1124031826300aa3ffc2cb84370cce039c86a87ab071e057a02ac00700c6098c207856500d24a3c510865700da015434e80f480ab001c2898069297e474c02a86a480c701a420780070aca4a3ca5f92371e3a039c51086570a2601b406d91d325b6015685287ab016a0152027c007047e020c78e40458066013c02289ab261a14e47ff82d9131e0802022c007008a08540fc829f00464b1407f8230808b010c0038577008a0fa40ca806308a610ac4488adf0a8a150c51b924b15c1018e0038577008a0b0c1f4852f15e6174c0ca8443000e376428986b901961d2c054404f800e15dc142821f07060d040228113062609a401e8007297e0004202808108fa114c8ba87750ef240f43bf87a129e2156c26682930d3207d4143403d89b209a2019c5e7000d00c601e8538805b07e420780070bb2159494794bf000243cc533825f0a120234027917a8017225c1754007800e00cc0058f530006009c016803f00ea01bc031800700163d4c016803f00063eb414080650b9e05040ce852f08f60be425f84ed0bd207c4018406f800e002c2778f6308f60196003800b1ea600b401f80630066064c0014063800e002c7a98033005a00fc0018027070e0e1496280750476031c1ab402d8112002e0058007005a000c9b88022805b002c1b2802d053e157402f803304ca0854040800718ce02dc3ba8361207a03749198247046218b4191402d801600b402dc0a5051d00b60058265298200ca006c12d235d001e06180070016087c1ad82f704d2003400183eb26b251341428141050d003627783830c65001e06190290002064400682930272001c1ad800b043e121c0378741016605443288eb9050a31244d980ef01920c4c1b393570692141418181e112fd0036814800106b6002c10f81650322003419a86c9030e04b446c400d80de055414288e50625002e019800b001a0294026400d8016016c0be8081005a09a423e84d90fe60a1420785e1001a01f40888292805b002c082803500be016c24783e9032a0dec9b880d1289a10dc21582cd013238642fc846701c2181401683450b9e10640ea405b8016052c021805b07d206546ec9371020a5134215807b04ae38641b9405b8016098426c847d02960204001804d081e) (ReplayFast.packedGroup 6 0x1cd426f86b100cd01d606c8bcc80e70004208887080e30004208842100df0934000406d86360002033cd8302e23652028c00108220024028406380021044004833d1de9017e000805f04e60004208800923c63bd40578059139e062415482a704923d9a02ec00123c6000c79d87670062017202fc00100c6178402f90290012478c00180651aa629dc6b140658282000a031c05f0bc217a481480091aaa36748298d6480bf000481485e11b2a15742f480a91abe17342bb84110012478c00189cb001635b492d852f25ca360c1368091015e42c431e80fb135d0176000800923c6000ca0e81411aa5016e00085e10bd200248f180031aaa36748998d9080af353c6ca91331b1501566b68d71028235ca028cef5055202bc02c89ce809f0b6c8d34045888a1fb201fcc7f02823222019c00123c6000c019803f00c2496c6c7402f9b0600bc6c4403f9d7e0504761402b8056362201ccea100c235da019cec500c23642018c55b002500be0a08d86804700048f18003015211f401180610057496c6ce40239b12064c768401da5fa3b7a004c00106360024017801900620004004802b0072008c00e94b302563d7c01f802123c6000c0228033027653048c88e8c80670004010801d29660024015812b1ebe00e401f802323c6011400180331ad61cac6c74033805604f40008021001200bc00c802b02563d7c01c803f0046478c0228003265a359c3958d7c80470004208803300d2008c00e85e9044a2e02022c00301e6530409940398002104413b8033003a52cc00480690bd2108c279802b02563d7c01c802f0032008499680f080730ed416783ac805700040048039005500fe0008009007300bc00c91e3000603ec018c001003a17a4208842309e601a4a5980330042008c13b91e300061f44139932d028e014401883ad05e20aa4186811b0de900c66138c1f185e2ebc4298c348057000401780190012104413b8539003a17a421184f300d200cc01091e3005600c47d48273028e08d405782a700a204741cf83ad0dde26144c18981130e169c2be8ca280635204000402b800200bc00c8009082209dc29c801d0bd2108c27994b300660084139824b028e00ac028811b00620aa4379803e8063003c00b8299141a1bd2015c00123c6074c7d482a8801722146ca4009a0520004015801d0bd2104401991e3001206447d4810d07763f02004c001001600742f494b300420024279803080570004005801d296600848f18003005640a40048039008a4b4476980611d7d011600091e30006364c0278d9480730004010801d2966002c01590290012478c00180fb08221ff40a74009801200b60168035808a39aa016c00123c6000c0258c670eea1da401680351ab639642ae808103fd00b600091e3000647dc73280611ab900ae00081790201002e000801d0bd252cc2088033004609dc8f1907104fe02bc184816900560eb41db800b24f20bfc04d402b8002478c001826b13fa05bc63684e123f10076000801d08221784838801901a50076000802b005a008c3538021003a015c16e85ed0bee18c4345805b09ea00e426f8753274e0efa01cc00109ea104413b85390072015463f405b800210440bc80af052e18c41584057800210440198277005a01c401182f1003a00ac353802123c609cc78680af002e003c00c8179265a4a0c27a8691113e016c02b811d046a0a743a980cf09d6137c731405b80021044786801904e63bcc07586ac80af0004038841107d63d544254055800213ac8f1800301f6104413b85390c7a0154968852f2052365202ad0e5135100e627a8e631cd639b433584e50c7a14bc03f401d800202a4015802d0042104413b85390ffa00e400e805503221f4402b405580021ff400080a900aa42ac0bc8d9b015e09b44e840558152114c27a8e6909b2276200ec001005602a401c802123c6000c0408055003a39a45038e7280ab530405440398002478c0018edd1956319c3ba82df205240f473a920f1b3900ae000802d082209dc8f180030d2a054c01c8503005602a402a8d9d298239d202ac0010152054c34a84110ffa015402bcd6508a614bc8b8841b2151015600084110ffa02a401c855b0b9a478c001808108a614bc300834d22e212fc73e402b805a028c01540538d32114c050404d910a14bc6b68091017900ae000802d0822054c34a80230d4e00848f18003009a4afc31c802b00a6364c06a8d9880a700048f1800300a63b7ca608e7080a700048f1800300a601d47354053a57e0792026c001009a137c20880390ab6054c34a85cd006600848f1800300a6009c0308055001203ec039912b019a3a9c7448fa90385015626f829480a7000426f84110072156c0a986950042035400091e3000600246c380fb0a163cec3b7876d0f6a1e242c082330cce4eda026c001082200e42ad81530d2a00cc010804d1b2a000420880390ab6054c34a80330042478c001804d009f496c6c1404d8002478c00185cd004e018472d80fb09d601cc066912b00a63ea40e18e84808b357c0308e5a802300048f18003006a00ac01e8011097a0022008c0fb298200446cc403d9cd63b7c07d88d71e16234c38585a521fd00d672e8ec729823612004c0091ac500ce0008059030202aa016c001082242bc0168033006a00f408e800104e610d201fc03f1362)) (q (ReplayFast.packedGroup 6 0x478c001800b004e002416e85ed0bee17ec128848d03b2156c1398f0d015e005c00c801104520054a4985cd003a0ca411a823f053a00848a9812b1f620fec01f8c8c8043000400580870012478c00180f7034200843a9875509be131a010ccab1c36313a00ec12f0001005600081ab034a06a452f91528023000400680070212011c3dd400f8d32014c3f1400d8002001c2778f6307fa004a003c001002200340038069082209dc00491e304e63c3400980af001e006402c87fd009e42c40c48063139e0ba41ca87c5086a08a402885e90c92005402287db07b10056002800b010e002427a80150042059c6ac80de80374294a6580491ffd0056000800903e6002c04091e30006009473440118002002400681f300da002c04091e30006004c2ad80b71cd900360088001001600248f18003060a0034a608e34801b00048f180030016009c00640118002478c00180790015001e005800500c2000400394b30022005400d806d1cbd006e00080150016001ca5980870059005600091e300064b44005401180020024005803b23c6000c01391af1cb1001e002800b00c20004005800923c6000c00381dd03e5001e000841124ca001400380010016478c0018027010e02a439e8034800f004401484d709c2001c72f40118002002c04091e30632000a002c06d0002104413b8015000a478c00180111d8e3b7c0158539003a02a43bd852f0ba618f4382855704323a54048896e802300048f180030016009c00887170e361dcc7d08f0b00610046000801123c6000c005802700364cd4018c00123c6000c97e8e70803700543be87151cd600048f18003006e002a00ac06d00020044240800b23c6000c00a8c9f194610446338453298209dc3ba87791ce21e443c48073005643d477283b909be26fc8b280f702d206d40ac815b05ce126c76c4015800210443fe827700221204005808123c6000c02594c107ce005473994b30bd2076c29c8e6509ae209c03581fe802b000403991e30006002ca6089fd002212041f38453009610443fe8277005609e465390f50a7245c42978b1f002a106c58784d9006100560008411010249144138edb0b4607fa008c001001600248f18003082209dc3fe8e33298207cc039806d00561a9c71c85391c76014c91f400580020024002841100da00447168e39211a38ec719800108224234005800923c6000c26f869908a653043fe865b162a13bc0f94011800201b4208800523c6000c0088c911946320c24083e7211a329a008c00104e6000420887fd04d600440368277078e00248f18ef5015e05a47d590b1002a192489a846709ae00a400d8e6a805300048f193ff0005005600080630012104405791e3216205a403680030016009c01e848107ba108a008c001000a002c00491e3000600a4026800100aa1aac014801508220b5c16d83c70016021c0048423009e1c4413c9027015e005c007827f00220c3c183809f096212b48eb4055800200a400a8411001600248f1800300aa42342118e731c763b8426b80fb1f010156000802923c6000c002800b0012013673290a71c5900a60008015000a0f1c00491e3000601b497d8e2d1da63b64240806f289a0f9c76d4015800a17a4014801500633b6c017c4ef005d00560148005002a135c26f8ed3005f056c9374015800200a42f08411000a0f1c00a8ed301aa3b6200ac00108220052014c00108220024139804f015d005611182d2800b002400580290002001401783ab0772002c09a826b0822005413b8c9121e900160058009182a30440028e32805f0004005813508fe123c13583c723c6000c013841100e609dc00a8c9123ee10ec936940d21ea3bac3b3875709ae02b477c81bb05ce05a419d8116802b00048f180030016009c00a4021800200240f9800b0102478c0018e6b004a398a00dc0010012478c0018e33003a4f6c00d401f80160184764401ba57a002e0008009060a00043e880010042002c00491e30036358401580e880370004005802123c6000c0048d511b324bf43bc87a1039a364a005c00100be478c036801b082209dc29c9029005601cc353801f021201d487a83b9001613bc004800300ae000402f801b0056007c01891e300da104413b8539205201cc353810900ea43d41dc800b09de0024001802f1aa602146c7403180620002017c00100be00ac00f91e300c9002e0008411084615dc001863d005e3654005804d0a5e06746b686bf01222b22017c0010ffa137c4b1845315720b04359936512c100ae00084f303b5007e000902900da104413b85390ffa36748488d9680370004139800100be01cc03885e90aee01b4084841104ee478c0018ef5002e003c02c8077003600bc14d809500ea00ac87a822500aa090c00f80c08037000420880af0bd2017c039806d021209dc8f183b9034643d400d8074805f0004150823f0fa200ae000807700be01c42f4857700da478c001807d037a04ac02d8fbf018200ac00091e3000601c42f4806d005e19b402e405b8002478c00180710bd201b401785cd00b601ec33580670a16250a03ec00123c6000c02f80710bd201b401784ef00b601ec335805d80ba019a03dc0710bd201b40194077800210440578ef500be01cc03680710bd21a9c084827723c6000c0d481a1034e006c03a90f5061e44d47f9846b00b6) (q (ReplayFast.packedGroup 3 0x5408390f4800700040038109082209dc039800500da002c0be800d002a43d48f18003004e021c004800f005e02b4398812907d6023ca26871d00223cc400980330936008a00ac0010016020400491e3000631bc63b83191811004e0058087028600e2008c00123c6000c0058027003e0cb475f400f801a0014005800702fa01b4015800f05920042007c001082200ac32d8073021209dc8f1836321ea173431b8c6f18ee003c63d401180820ee4110867b062100360008411000e01cc08487fd001a09dc77580010086104478680130aea15cc00b83fd00350036000800700563864021800d00da104432d8277000a) (ReplayFast.packedGroup 0 0x111b60014003806d001a000c0008109082209dc039800b02fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33504 : (runProg 6 (evenMask 217) (s33504,get4 s33504 0) p33504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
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
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  intro h8 h35 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h104 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s33504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z964 91),Z5215,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1958,Z6234,Z1958,Z1958⟩,⟨(R u121 Z2940 121),(R Z7302 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4580 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1186 85),Z5494,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2291 37),Z6662,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3200,Z7521,Z3200,Z3200⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4783 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1423 91),Z5789,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2523 121),Z6803,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3321⟩,⟨⟨Z761,Z4906,Z761,Z761⟩,⟨(R u27 Z1559 27),Z5988,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2774 u38 38),Z6995,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4256,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1026 88),Z5322,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z6310,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨(R u121 Z2980 121),Z7356,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4652,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5606,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z2353 u38 38),Z6703,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3258 u111 111),Z7691,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4833 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1482 85),Z5832,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2588 u116 116),Z6872,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3380⟩,⟨⟨Z804,Z5029,Z804,Z804⟩,⟨Z1622,Z6030,Z1622,Z1622⟩,⟨Z2806,Z7054,Z2806,Z2806⟩,Z3754⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4408,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1112,Z5392,Z1112,Z1112⟩,⟨(R u74 Z2150 74),Z6380,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7401,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z491 74),Z4716,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1329,Z5735,Z1329,Z1329⟩,⟨Z2386,Z6730,Z2386,Z2386⟩,⟨Z3275,Z7756,Z3275,Z3275⟩⟩,⟨⟨(R Z692 u10 10),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1513,Z5853,Z1513,Z1513⟩,⟨(R u52 Z2651 52),Z6899,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3488⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5082,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6082 u111 111),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2853,Z7084,Z2853,Z2853⟩,Z3835⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4504,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1135 88),Z5441,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z2226 44),Z6528,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3149 121),Z7452,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4759 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),(R Z5765 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2442 44),(R Z6774 u111 111),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3299,(R Z7847 u111 111),Z3299,Z3299⟩⟩,⟨⟨Z713,(R (R Z4887 u8 8) u72 72),Z713,Z713⟩,⟨Z1537,Z5871,Z1537,Z1537⟩,⟨(R u37 Z2708 37),Z6943,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3613⟩,⟨⟨Z918,Z5171,Z918,Z918⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z6116,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7135,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,(R (R Z3988 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4100,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),(R Z5273 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1972 37),Z6256,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2944 121),Z7309,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4596,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1190 85),Z5500,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2320 101),Z6668,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3204,Z7529,Z3204,Z3204⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4794 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1427 91),Z5799,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,Z6833,Z2541,Z2541⟩,Z3341⟩,⟨⟨(R Z773 u111 111),Z4947,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1572 27),Z6008,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2779 u38 38),Z7000,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4292,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1039 u116 116),Z5341,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z2086 u33 33),(R Z6330 u111 111),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7361,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4668,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5661,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z2358,Z6710,Z2358,Z2358⟩,⟨(R Z3263 u111 111),Z7696,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4852 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1496,Z5839,Z1496,Z1496⟩,⟨Z2592,(R Z6877 u111 111),Z2592,Z2592⟩,Z3386⟩,⟨⟨Z810,Z5037,Z810,Z810⟩,⟨Z1636,Z6040,Z1636,Z1636⟩,⟨Z2815,(R Z7063 u111 111),Z2815,Z2815⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4440,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z5404,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u74 Z2162 74),Z6393,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7409,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z499 74),Z4732,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u74 Z1347 74),Z5744,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2398,Z6737,Z2398,Z2398⟩,⟨Z3279,(R Z7761 u111 111),Z3279,Z3279⟩⟩,⟨⟨Z700,(R (R Z4870 u8 8) u72 72),Z700,Z700⟩,⟨Z1518,Z5857,Z1518,Z1518⟩,⟨(R u52 Z2658 52),Z6921,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3572⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5096,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6093,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2857,Z7092,Z2857,Z2857⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4528,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1140,Z5458,Z1140,Z1140⟩,⟨(R u44 Z2233 44),Z6532,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3160,Z7478,Z3160,Z3160⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4763 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),(R Z5772 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2451,Z6779,Z2451,Z2451⟩,Z3303⟩,⟨⟨Z724,(R (R Z4891 u8 8) u72 72),Z724,Z724⟩,⟨Z1543,Z5954,Z1543,Z1543⟩,⟨(R u101 Z2734 101),Z6949,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩,⟨⟨Z925,Z5176,Z925,Z925⟩,⟨(R u104 Z1857 104),Z6131,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7161,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z5291,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6281,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2953 57),Z7318,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4621,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u88 Z1231 88),Z5505,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2333,(R Z6680 u111 111),Z2333,Z2333⟩,⟨Z3208,Z7555,Z3208,Z3208⟩⟩,⟨⟨Z621,(R (R Z4804 u8 8) u72 72),Z621,Z621⟩,⟨Z1446,Z5819,Z1446,Z1446⟩,⟨Z2560,Z6838,Z2560,Z2560⟩,Z3355⟩,⟨⟨Z777,(R Z5014 u36 36),Z777,Z777⟩,⟨(R u91 Z1586 91),Z6020,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2790,Z7026,Z2790,Z2790⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4308,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1083 85),Z5366,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u121 Z2106 121),Z6341,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7387,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4684,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5703,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2371,Z6716,Z2371,Z2371⟩,⟨Z3267,Z7722,Z3267,Z3267⟩⟩,⟨⟨Z675,(R (R Z4856 u8 8) u72 72),Z675,Z675⟩,⟨Z1503,Z5844,Z1503,Z1503⟩,⟨(R u52 (R u35 Z2604 35) 52),Z6885,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3443⟩,⟨⟨Z819,Z5051,Z819,Z819⟩,⟨Z1644,Z6046,Z1644,Z1644⟩,⟨Z2827,Z7068,Z2827,Z2827⟩,Z3813⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z4460,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u85 Z1126 85),Z5410,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 (R u35 Z2172 35) 44),Z6494,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R u57 Z3112 57),(R Z7439 u111 111),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4745 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1355,Z5750,Z1355,Z1355⟩,⟨Z2406,Z6745,Z2406,Z2406⟩,⟨Z3283,Z7768,Z3283,Z3283⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4878 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1527,Z5862,Z1527,Z1527⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6929,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3579⟩,⟨⟨Z898,Z5135,Z898,Z898⟩,⟨Z1752,Z6100,Z1752,Z1752⟩,⟨Z2861,Z7122,Z2861,Z2861⟩,Z3875⟩⟩,⟨⟨⟨Z181,Z4544,Z181,Z181⟩,⟨(R u88 (R u85 Z1176 85) 88),(R Z5469 u36 36),(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R u44 Z2242 44),Z6558,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3178,Z7486,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),(R Z5776 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2477,(R Z6788 u111 111),Z2477,Z2477⟩,Z3308⟩,⟨⟨Z739,(R (R Z4896 u8 8) u72 72),Z739,Z739⟩,⟨Z1547,Z5966,Z1547,Z1547⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6957,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3641⟩,⟨⟨Z931,Z5180,Z931,Z931⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6150 u111 111),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2932 121),(R Z7166 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4024 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z1005 52),Z5303,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u104 Z2045 104),Z6290,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u121 Z2976 121),(R Z7348 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4633,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u88 Z1238 88),Z5587,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2345,(R Z6686 u111 111),Z2345,Z2345⟩,⟨Z3219,(R Z7560 u111 111),Z3219,Z3219⟩⟩,⟨⟨Z643,(R (R Z4809 u8 8) u72 72),Z643,Z643⟩,⟨(R u85 Z1475 85),Z5825,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2584,Z6846,Z2584,Z2584⟩,Z3373⟩,⟨⟨Z789,(R Z5020 u36 36),Z789,Z789⟩,⟨(R u91 Z1596 91),Z6024,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2802 u102 102),Z7034,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4348,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5376 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u44 Z2118 44),Z6358,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z3052,Z7395,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z450 65),Z4696,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5725,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2379 u102 102),Z6725,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3271,Z7730,Z3271,Z3271⟩⟩,⟨⟨Z685,(R (R (R Z4861 u8 8) u36 36) u72 72),Z685,Z685⟩,⟨Z1508,Z5849,Z1508,Z1508⟩,⟨(R (R Z2645 u99 99) u116 116),Z6891,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3456⟩,⟨⟨(R Z827 u72 72),Z5071,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u88 Z1649 88),Z6062,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2837,(R Z7077 u111 111),Z2837,Z2837⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4476 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1130 85),Z5417,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2219 u108 108) u111 111),Z6522,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u121 Z3138 121),Z7447,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4751 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1380 91),(R Z5760 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2436 44),Z6765,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3291,Z7840,Z3291,Z3291⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4883 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1532,Z5866,Z1532,Z1532⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6935,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3598⟩,⟨⟨Z909,(R Z5152 u36 36),Z909,Z909⟩,⟨(R Z1760 u102 102),Z6109,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u104 Z2888 104),Z7127,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3890⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4560 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1181 88),Z5489,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6566,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3193,Z7516,Z3193,Z3193⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4778 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1402 27),(R Z5783 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),Z6795,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3315⟩,⟨⟨Z752,(R (R Z4900 u8 8) u72 72),Z752,Z752⟩,⟨Z1551,Z5973,Z1551,Z1551⟩,⟨Z2755,(R Z6987 u111 111),Z2755,Z2755⟩,Z3647⟩,⟨⟨Z935,Z5190,Z935,Z935⟩,⟨(R u101 Z1898 101),Z6161,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2936 121),Z7293,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4036 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4084 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z5221,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z6236,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u121 Z2941 121),Z7304,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4584 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1187 85),Z5496,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2307 101),Z6664,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3201,Z7525,Z3201,Z3201⟩⟩,⟨⟨Z596,(R (R Z4784 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1424 91),Z5793,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2525 121),Z6804,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3322⟩,⟨⟨Z764,Z4907,Z764,Z764⟩,⟨(R u27 Z1564 27),Z5990,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2776 u38 38),(R Z6996 u111 111),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4272,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 Z1027 88),Z5324,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z6312,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨(R u121 Z2981 121),(R Z7357 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4656,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u88 Z1249 88),Z5643,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2354 u38 38),Z6704,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3259,(R Z7692 u111 111),Z3259,Z3259⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4838 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1483,Z5834,Z1483,Z1483⟩,⟨(R Z2589 u116 116),Z6873,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3382⟩,⟨⟨Z806,Z5031,Z806,Z806⟩,⟨(R Z1627 u24 24),Z6031,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2808,Z7057,Z2808,Z2808⟩,Z3756⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4412,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1113,Z5394,Z1113,Z1113⟩,⟨(R u74 Z2152 74),(R Z6384 u111 111),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z3100 u116 116),Z7405,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z495 74),Z4720,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1330 u10 10),Z5736,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2388,Z6732,Z2388,Z2388⟩,⟨Z3276,Z7757,Z3276,Z3276⟩⟩,⟨⟨(R Z694 u10 10),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1514,Z5854,Z1514,Z1514⟩,⟨(R u52 Z2652 52),Z6900,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3491⟩,⟨⟨(R u65 Z866 65),Z5083,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6084 u111 111),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2854,Z7085,Z2854,Z2854⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4512,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 Z1136 88),Z5443,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2227 44),Z6529,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3150 121),(R Z7474 u111 111),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4760 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z5767 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2445,Z6776,Z2445,Z2445⟩,⟨Z3300,(R Z7848 u111 111),Z3300,Z3300⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4888 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1538,Z5872,Z1538,Z1538⟩,⟨(R Z2722 u21 21),Z6944,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3614⟩,⟨⟨Z920,Z5172,Z920,Z920⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z6128,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨(R u104 Z2899 104),Z7136,(R u104 Z2899 104),(R u104 Z2899 104)⟩,(R (R Z3992 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z5279,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1973 37),Z6270,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2945 121),Z7310,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4600,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨(R u101 Z2322 101),Z6670,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3205,Z7530,Z3205,Z3205⟩⟩,⟨⟨Z608,(R (R Z4795 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1428 91),Z5805,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2553 52),(R Z6834 u111 111),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3351⟩,⟨⟨(R Z774 u111 111),Z4948,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u91 Z1580 91),(R Z6010 u111 111),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2780,(R Z7022 u111 111),Z2780,Z2780⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4296,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1070 85),Z5350,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2093 121),(R Z6332 u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7383 u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4672,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5674,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2359,Z6712,Z2359,Z2359⟩,⟨Z3264,(R Z7718 u111 111),Z3264,Z3264⟩⟩,⟨⟨Z671,(R (R Z4853 u8 8) u72 72),Z671,Z671⟩,⟨Z1500,Z5840,Z1500,Z1500⟩,⟨(R Z2593 u116 116),Z6881,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3388⟩,⟨⟨Z813,Z5039,Z813,Z813⟩,⟨(R u88 Z1640 88),Z6041,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2817,Z7065,Z2817,Z2817⟩,Z3806⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4444,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z5405,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u74 Z2163 74),Z6394,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z3105,Z7410,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z500 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1350 74),Z5747,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2401,Z6738,Z2401,Z2401⟩,⟨Z3280,(R Z7762 u111 111),Z3280,Z3280⟩⟩,⟨⟨Z701,(R (R Z4872 u8 8) u72 72),Z701,Z701⟩,⟨Z1520,Z5858,Z1520,Z1520⟩,⟨(R u52 Z2660 52),Z6922,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3574⟩,⟨⟨Z883,Z5097,Z883,Z883⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6094,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2858,Z7093,Z2858,Z2858⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4532,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1141,Z5462,Z1141,Z1141⟩,⟨(R u44 Z2235 44),Z6546,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3172,(R Z7480 u111 111),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4765 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),(R Z5773 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2454 44),Z6782,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3304⟩,⟨⟨Z726,(R (R Z4893 u8 8) u72 72),Z726,Z726⟩,⟨Z1544,Z5956,Z1544,Z1544⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6953,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3635⟩,⟨⟨Z927,Z5177,Z927,Z927⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z6132,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u57 Z2929 57),Z7162,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4164,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z5294,Z985,Z985⟩,⟨(R u101 Z2000 101),Z6282,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2973 121),Z7319,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4624,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1232 88),Z5506,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2339,(R Z6681 u111 111),Z2339,Z2339⟩,⟨Z3209,Z7556,Z3209,Z3209⟩⟩,⟨⟨Z622,(R (R Z4806 u8 8) u72 72),Z622,Z622⟩,⟨Z1447,Z5820,Z1447,Z1447⟩,⟨Z2573,Z6842,Z2573,Z2573⟩,Z3357⟩,⟨⟨Z778,(R Z5016 u36 36),Z778,Z778⟩,⟨(R u91 Z1590 91),Z6021,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2792,(R Z7028 u111 111),Z2792,Z2792⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4312,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1086 85),Z5370,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u121 Z2109 121),Z6342,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7389 u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4688,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5710 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2374,Z6717,Z2374,Z2374⟩,⟨Z3268,(R Z7724 u111 111),Z3268,Z3268⟩⟩,⟨⟨Z679,(R (R Z4857 u8 8) u72 72),Z679,Z679⟩,⟨Z1504,Z5845,Z1504,Z1504⟩,⟨(R (R Z2641 u99 99) u116 116),Z6886,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3445⟩,⟨⟨Z822,Z5065,Z822,Z822⟩,⟨(R u88 Z1646 88),Z6048,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2829,Z7071,Z2829,Z2829⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1127 85),Z5411,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6512,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u121 Z3132 121),Z7441,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4747 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1377 27),Z5751,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2407,Z6746,Z2407,Z2407⟩,⟨Z3284,(R Z7834 u111 111),Z3284,Z3284⟩⟩,⟨⟨Z706,(R (R Z4879 u8 8) u72 72),Z706,Z706⟩,⟨Z1529,Z5863,Z1529,Z1529⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6930,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3589⟩,⟨⟨Z901,Z5144,Z901,Z901⟩,⟨Z1753,Z6105,Z1753,Z1753⟩,⟨(R u52 Z2864 52),(R Z7123 u111 111),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3881⟩⟩,⟨⟨⟨Z182,Z4548,Z182,Z182⟩,⟨(R u88 (R u85 Z1177 85) 88),(R Z5470 u36 36),(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6561,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3181,Z7487,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4775 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R Z5779 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u104 Z2481 104),Z6790,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3309⟩,⟨⟨Z742,(R (R Z4897 u8 8) u72 72),Z742,Z742⟩,⟨Z1548,Z5968,Z1548,Z1548⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6958,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3642⟩,⟨⟨Z932,Z5181,Z932,Z932⟩,⟨(R u101 Z1894 101),(R Z6152 u111 111),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2933 121),Z7170,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4240,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1016 88),Z5307,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u104 Z2054 104),Z6292,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2977 121),Z7350,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z300,Z4636,Z300,Z300⟩,⟨(R u88 Z1240 88),Z5594,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2348,(R Z6688 u111 111),Z2348,Z2348⟩,⟨Z3233,Z7564,Z3233,Z3233⟩⟩,⟨⟨Z644,(R (R Z4810 u8 8) u72 72),Z644,Z644⟩,⟨Z1476,Z5828,Z1476,Z1476⟩,⟨Z2585,Z6847,Z2585,Z2585⟩,Z3375⟩,⟨⟨Z790,Z5021,Z790,Z790⟩,⟨(R u91 Z1597 91),Z6026,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2803 u102 102),Z7035,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3750⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4356,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5377 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u44 Z2128 44),Z6360,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7396,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨(R u74 Z486 74),Z4700,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5729,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2380 u102 102),(R Z6726 u111 111),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3272,Z7731,Z3272,Z3272⟩⟩,⟨⟨Z686,(R (R (R Z4862 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨Z1509,Z5850,Z1509,Z1509⟩,⟨(R Z2646 u99 99),Z6895,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3469⟩,⟨⟨(R Z828 u72 72),Z5072,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u88 Z1650 88),Z6064,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2839,Z7079,Z2839,Z2839⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1131 85),Z5425,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6524,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z3142 121),(R Z7448 u111 111),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4753 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1381 91),(R Z5761 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2438,Z6768,Z2438,Z2438⟩,⟨Z3293,Z7841,Z3293,Z3293⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4884 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1533,Z5867,Z1533,Z1533⟩,⟨Z2700,Z6936,Z2700,Z2700⟩,Z3601⟩,⟨⟨Z911,(R Z5154 u36 36),Z911,Z911⟩,⟨(R Z1761 u102 102),Z6111,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u88 Z2889 88),Z7131,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3891⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4568 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1182 88),Z5490,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2276,Z6568,Z2276,Z2276⟩,⟨Z3194,(R Z7517 u111 111),Z3194,Z3194⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4780 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1404 27),(R Z5785 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2499 57),Z6796,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3316⟩,⟨⟨Z753,(R (R Z4901 u8 8) u72 72),Z753,Z753⟩,⟨Z1552,Z5974,Z1552,Z1552⟩,⟨Z2762,Z6989,Z2762,Z2762⟩,Z3649⟩,⟨⟨(R u27 Z941 27),Z5191,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),Z6162,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2937 121),Z7296,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4040 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4088,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z970 91),(R Z5270 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6238,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u121 Z2942 121),Z7305,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4588 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),Z5498,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2310 101),Z6665,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3202,(R Z7526 u111 111),Z3202,Z3202⟩⟩,⟨⟨(R u74 Z602 74),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1425 91),Z5796,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),Z6805,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3326⟩,⟨⟨Z771,Z4917,Z771,Z771⟩,⟨(R u27 Z1565 27),Z5992,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2777 u38 38),Z6998,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨Z35,(R Z4276 u36 36),Z35,Z35⟩,⟨Z1029,Z5326,Z1029,Z1029⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6326,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2982 121),Z7359,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z326,Z4660,Z326,Z326⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5648,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R Z2355 u38 38),Z6706,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3260 u111 111),Z7694,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4843 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1487 85),Z5836,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2590 u116 116),(R Z6875 u111 111),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3384⟩,⟨⟨Z807,Z5033,Z807,Z807⟩,⟨(R u88 Z1634 88),Z6032,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2811,Z7058,Z2811,Z2811⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4416,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨Z2160,Z6390,Z2160,Z2160⟩,⟨(R Z3101 u108 108),(R Z7406 u111 111),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z496 74),Z4724,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1344,Z5737,Z1344,Z1344⟩,⟨Z2389,Z6733,Z2389,Z2389⟩,⟨Z3277,Z7758,Z3277,Z3277⟩⟩,⟨⟨(R u74 Z698 74),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1515,Z5855,Z1515,Z1515⟩,⟨(R u52 Z2654 52),Z6917,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3495⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5085,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6090,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2855,Z7089,Z2855,Z2855⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4516 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 Z1137 88),Z5451,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2229 44),Z6530,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3155,Z7476,Z3155,Z3155⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4761 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z5769 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2447 44),Z6777,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3301,Z7852,Z3301,Z3301⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4889 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1539,Z5874,Z1539,Z1539⟩,⟨(R u101 Z2729 101),Z6945,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩,⟨⟨Z922,Z5174,Z922,Z922⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z6129,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R u88 Z2900 88),(R Z7158 u111 111),(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4108,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z979 91),Z5287,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1974 37),Z6272,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2947 57),(R Z7315 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4608,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1194,Z5502,Z1194,Z1194⟩,⟨(R Z2325 u111 111),Z6672,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3206,(R Z7552 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4796 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1429 91),Z5817,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2554 52),Z6836,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3352⟩,⟨⟨(R Z775 u111 111),Z4949,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u91 Z1584 91),(R Z6012 u111 111),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2781,Z7024,Z2781,Z2781⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4300,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1077 85),Z5352,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u121 Z2096 121),Z6338,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7385,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4676,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1254,Z5693,Z1254,Z1254⟩,⟨Z2367,Z6713,Z2367,Z2367⟩,⟨Z3265,Z7720,Z3265,Z3265⟩⟩,⟨⟨Z673,(R (R Z4854 u8 8) u72 72),Z673,Z673⟩,⟨Z1501,Z5841,Z1501,Z1501⟩,⟨Z2594,Z6882,Z2594,Z2594⟩,Z3390⟩,⟨⟨Z815,Z5047,Z815,Z815⟩,⟨(R u88 Z1641 88),Z6042,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2821,Z7066,Z2821,Z2821⟩,Z3810⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4448,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u88 (R u85 Z1124 85) 88),Z5408,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨(R Z2164 u108 108),Z6398,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z3106 57),Z7434,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4743 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u74 Z1352 74),Z5748,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2403,Z6742,Z2403,Z2403⟩,⟨Z3281,Z7766,Z3281,Z3281⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4874 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1521,Z5860,Z1521,Z1521⟩,⟨(R u52 Z2662 52),Z6926,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3575⟩,⟨⟨Z894,Z5099,Z894,Z894⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6096,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2859,Z7094,Z2859,Z2859⟩,Z3868⟩⟩,⟨⟨⟨Z175,Z4536,Z175,Z175⟩,⟨Z1148,(R Z5467 u36 36),Z1148,Z1148⟩,⟨(R u44 Z2236 44),(R Z6550 u111 111),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3173,(R Z7481 u111 111),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4766 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),(R Z5774 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 Z2475 104),Z6783,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3305⟩,⟨⟨Z728,(R (R Z4894 u8 8) u72 72),Z728,Z728⟩,⟨Z1545,Z5958,Z1545,Z1545⟩,⟨(R u101 Z2738 101),(R Z6954 u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩,⟨⟨Z929,Z5178,Z929,Z929⟩,⟨(R u37 Z1879 37),Z6146,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2930 121),(R Z7164 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4020 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4180,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z5297,Z989,Z989⟩,⟨(R u104 Z2042 104),Z6283,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2974 121),Z7343,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4628,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1234 88),Z5507,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2341,(R Z6682 u111 111),Z2341,Z2341⟩,⟨Z3210,(R Z7558 u111 111),Z3210,Z3210⟩⟩,⟨⟨Z640,(R (R Z4807 u8 8) u72 72),Z640,Z640⟩,⟨(R Z1469 u21 21),Z5822,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2574,(R Z6843 u111 111),Z2574,Z2574⟩,Z3359⟩,⟨⟨Z780,(R Z5017 u36 36),Z780,Z780⟩,⟨(R u91 Z1591 91),Z6022,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2794,(R Z7029 u111 111),Z2794,Z2794⟩,Z3746⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4320,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5372,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2112,Z6344,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7390 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4692,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5713 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2376 u102 102),Z6720,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3269,(R Z7725 u111 111),Z3269,Z3269⟩⟩,⟨⟨Z680,(R (R Z4858 u8 8) u72 72),Z680,Z680⟩,⟨Z1505,Z5847,Z1505,Z1505⟩,⟨(R Z2642 u116 116),Z6887,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3446⟩,⟨⟨(R Z824 u72 72),Z5066,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u88 Z1647 88),Z6058,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2830,Z7072,Z2830,Z2830⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4468,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1128 85),Z5412,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 (R u35 Z2179 35) 44),(R Z6514 u111 111),(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u121 Z3136 121),Z7442,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4748 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1378 91),Z5752,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2408,Z6747,Z2408,Z2408⟩,⟨Z3285,(R Z7835 u111 111),Z3285,Z3285⟩⟩,⟨⟨Z707,(R (R Z4880 u8 8) u72 72),Z707,Z707⟩,⟨Z1530,Z5864,Z1530,Z1530⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6931,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3593⟩,⟨⟨Z906,Z5147,Z906,Z906⟩,⟨Z1754,Z6106,Z1754,Z1754⟩,⟨(R u52 Z2870 52),Z7125,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3883⟩⟩,⟨⟨⟨Z187,Z4552,Z187,Z187⟩,⟨(R u88 (R u85 Z1178 85) 88),Z5481,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6562,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3186,Z7488,Z3186,Z3186⟩⟩,⟨⟨Z560,(R (R Z4776 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1399 27),(R Z5780 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2484 u108 108) u111 111),Z6791,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3312⟩,⟨⟨Z744,(R (R Z4898 u8 8) u72 72),Z744,Z744⟩,⟨Z1549,Z5970,Z1549,Z1549⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6982,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3644⟩,⟨⟨Z933,Z5184,Z933,Z933⟩,⟨(R u101 Z1895 101),Z6158,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2934 121),Z7171,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4032 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4244,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5320,Z1018,Z1018⟩,⟨(R u104 (R Z2058 u102 102) 104),Z6294,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u121 Z2978 121),Z7351,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4640,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u88 Z1242 88),Z5596,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z2350 u38 38),Z6701,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3239,Z7565,Z3239,Z3239⟩⟩,⟨⟨Z647,(R (R Z4811 u8 8) u72 72),Z647,Z647⟩,⟨Z1477,Z5829,Z1477,Z1477⟩,⟨Z2586,(R Z6869 u111 111),Z2586,Z2586⟩,Z3376⟩,⟨⟨Z793,Z5022,Z793,Z793⟩,⟨(R u91 Z1598 91),Z6028,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2804 u102 102),Z7036,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4360,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5378 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 Z2129 44),Z6362,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7397,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R u74 Z488 74),Z4704,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5732,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2381 u102 102),Z6728,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3273,Z7732,Z3273,Z3273⟩⟩,⟨⟨Z687,(R (R (R Z4863 u8 8) u36 36) u72 72),Z687,Z687⟩,⟨Z1510,Z5851,Z1510,Z1510⟩,⟨(R u52 Z2648 52),(R Z6896 u111 111),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3470⟩,⟨⟨(R Z829 u72 72),Z5076,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u88 Z1652 88),Z6078,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2841,Z7080,Z2841,Z2841⟩,Z3824⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4496,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u88 Z1132 88),Z5431,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z6525,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨(R u121 Z3143 121),Z7450,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4757 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),(R Z5763 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2439,Z6769,Z2439,Z2439⟩,⟨Z3294,Z7842,Z3294,Z3294⟩⟩,⟨⟨Z711,(R (R Z4885 u8 8) u72 72),Z711,Z711⟩,⟨Z1534,Z5869,Z1534,Z1534⟩,⟨(R u37 Z2703 37),Z6940,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3602⟩,⟨⟨Z913,Z5159,Z913,Z913⟩,⟨Z1762,Z6112,Z1762,Z1762⟩,⟨(R u104 Z2893 104),(R Z7132 u111 111),(R u104 Z2893 104),(R u104 Z2893 104)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4572 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1183 88),Z5491,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u37 Z2278 37),(R Z6654 u111 111),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3198,Z7519,Z3198,Z3198⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4781 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1421 91),(R Z5786 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),Z6800,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3317⟩,⟨⟨Z755,(R (R Z4902 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1554 27),Z5975,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2768,Z6990,Z2768,Z2768⟩,Z3651⟩,⟨⟨(R u27 Z945 27),Z5192,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z6164,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2938 121),Z7297,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4096,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),(R Z5272 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6240,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u121 Z2943 121),Z7306,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z247,Z4592,Z247,Z247⟩,⟨(R u85 Z1189 85),Z5499,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2311 101),Z6666,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3203,Z7528,Z3203,Z3203⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4793 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1426 91),Z5797,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2537,Z6829,Z2537,Z2537⟩,Z3327⟩,⟨⟨(R Z772 u111 111),Z4919,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u27 Z1570 27),Z6006,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2778 u38 38),Z6999,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4288,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1032 88),Z5340,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u57 Z2067 57),Z6328,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2999,Z7360,Z2999,Z2999⟩⟩,⟨⟨Z343,Z4664,Z343,Z343⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5659,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2356,Z6708,Z2356,Z2356⟩,⟨(R Z3262 u111 111),Z7695,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4846 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1493 85),Z5838,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2591 u116 116),(R Z6876 u111 111),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3385⟩,⟨⟨Z809,Z5035,Z809,Z809⟩,⟨Z1635,Z6038,Z1635,Z1635⟩,⟨Z2813,Z7062,Z2813,Z2813⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4428,Z88,Z88⟩,⟨Z1115,Z5403,Z1115,Z1115⟩,⟨(R u74 Z2161 74),Z6392,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7408,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4728,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1345 74),Z5741,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2392,Z6734,Z2392,Z2392⟩,⟨Z3278,(R Z7760 u111 111),Z3278,Z3278⟩⟩,⟨⟨Z699,(R (R Z4869 u8 8) u72 72),Z699,Z699⟩,⟨Z1516,Z5856,Z1516,Z1516⟩,⟨(R u52 Z2656 52),Z6918,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3563⟩,⟨⟨(R u65 Z872 65),Z5086,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1712,Z6092,Z1712,Z1712⟩,⟨Z2856,(R Z7090 u111 111),Z2856,Z2856⟩,Z3854⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4524,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1139,Z5452,Z1139,Z1139⟩,⟨(R u44 Z2230 44),Z6531,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3158,Z7477,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4762 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R Z5771 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2448 44),Z6778,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3302⟩,⟨⟨Z721,(R (R Z4890 u8 8) u72 72),Z721,Z721⟩,⟨Z1540,Z5946,Z1540,Z1540⟩,⟨(R u101 Z2732 101),Z6948,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩,⟨⟨Z924,Z5175,Z924,Z924⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6130,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7160,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,(R (R (R Z4009 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z5288,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6274 u111 111),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2952 57),Z7317,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z272 u38 38),Z4612,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1228 88),Z5503,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2329,(R Z6678 u111 111),Z2329,Z2329⟩,⟨Z3207,Z7554,Z3207,Z3207⟩⟩,⟨⟨Z618,(R (R (R Z4803 u8 8) u36 36) u72 72),Z618,Z618⟩,⟨(R u91 Z1430 91),Z5818,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2557 52),Z6837,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3353⟩,⟨⟨(R Z776 u111 111),(R Z5013 u36 36),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u91 Z1585 91),Z6018,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2784,Z7025,Z2784,Z2784⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4304,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1079 85),Z5361,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u121 Z2102 121),Z6340,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7386,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4680,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5700,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2368,Z6715,Z2368,Z2368⟩,⟨Z3266,Z7721,Z3266,Z3266⟩⟩,⟨⟨Z674,(R (R Z4855 u8 8) u72 72),Z674,Z674⟩,⟨Z1502,Z5843,Z1502,Z1502⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6883,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3441⟩,⟨⟨Z816,Z5048,Z816,Z816⟩,⟨(R u88 Z1643 88),Z6044,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2824,Z7067,Z2824,Z2824⟩,Z3811⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z4456,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u88 (R u85 Z1125 85) 88),Z5409,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,⟨Z2170,Z6400,Z2170,Z2170⟩,⟨(R u57 Z3110 57),Z7438,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4744 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1353 74),Z5749,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2404,(R Z6743 u111 111),Z2404,Z2404⟩,⟨Z3282,Z7767,Z3282,Z3282⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4876 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1525,Z5861,Z1525,Z1525⟩,⟨(R u52 Z2665 52),(R Z6927 u111 111),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3577⟩,⟨⟨Z896,Z5100,Z896,Z896⟩,⟨(R (R Z1737 u33 33) u38 38),Z6098,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u52 Z2860 52),Z7118,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3873⟩⟩,⟨⟨⟨Z176,Z4540,Z176,Z176⟩,⟨(R u88 (R u85 Z1175 85) 88),(R Z5468 u36 36),(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R u44 Z2239 44),(R Z6552 u111 111),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3174,(R Z7482 u111 111),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4773 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),(R Z5775 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u104 Z2476 104),Z6787,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3306⟩,⟨⟨Z733,(R (R Z4895 u8 8) u72 72),Z733,Z733⟩,⟨Z1546,Z5960,Z1546,Z1546⟩,⟨(R u101 Z2740 101),Z6956,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩,⟨⟨Z930,Z5179,Z930,Z930⟩,⟨(R u37 Z1885 37),Z6148,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2931 121),(R Z7165 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4021 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4184,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z999 52),Z5299,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u104 Z2043 104),Z6285,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u121 Z2975 121),Z7347,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4632,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1236 88),Z5561,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2342,(R Z6684 u111 111),Z2342,Z2342⟩,⟨Z3211,(R Z7559 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z642,(R (R Z4808 u8 8) u72 72),Z642,Z642⟩,⟨Z1470,Z5824,Z1470,Z1470⟩,⟨Z2577,Z6845,Z2577,Z2577⟩,Z3372⟩,⟨⟨Z783,(R Z5018 u36 36),Z783,Z783⟩,⟨(R u91 Z1592 91),Z6023,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2800 u102 102),(R Z7030 u111 111),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4328,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5374 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2117,Z6346,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7391 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4693,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5714 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2377 u102 102),Z6721,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3270,(R Z7726 u111 111),Z3270,Z3270⟩⟩,⟨⟨Z681,(R (R (R Z4860 u8 8) u36 36) u72 72),Z681,Z681⟩,⟨Z1507,Z5848,Z1507,Z1507⟩,⟨(R (R Z2644 u99 99) u116 116),Z6890,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3454⟩,⟨⟨(R Z825 u72 72),Z5067,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1648,Z6060,Z1648,Z1648⟩,⟨Z2832,Z7076,Z2832,Z2832⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1129 85),Z5415,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z6516 u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨(R u121 Z3137 121),Z7443,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4750 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1379 91),(R Z5757 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2435,Z6764,Z2435,Z2435⟩,⟨Z3290,(R Z7836 u111 111),Z3290,Z3290⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4882 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1531,Z5865,Z1531,Z1531⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6932,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3595⟩,⟨⟨Z908,(R Z5151 u36 36),Z908,Z908⟩,⟨(R Z1759 u102 102),Z6107,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2887,Z7126,Z2887,Z2887⟩,Z3888⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4556 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1180 88),Z5487,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6564,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3192,Z7512,Z3192,Z3192⟩⟩,⟨⟨Z565,(R (R Z4777 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1400 27),(R Z5781 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2488,Z6792,Z2488,Z2488⟩,Z3314⟩,⟨⟨Z751,(R (R Z4899 u8 8) u72 72),Z751,Z751⟩,⟨Z1550,Z5972,Z1550,Z1550⟩,⟨Z2753,Z6986,Z2753,Z2753⟩,Z3645⟩,⟨⟨Z934,Z5186,Z934,Z934⟩,⟨(R u101 Z1896 101),Z6160,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2935 121),Z7172,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4033 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4252,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1021 88),Z5321,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6308,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2979 121),Z7352,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4644,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u88 Z1245 88),Z5604,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R Z2351 u38 38),Z6702,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3246,Z7566,Z3246,Z3246⟩⟩,⟨⟨Z660,(R (R Z4827 u8 8) u72 72),Z660,Z660⟩,⟨(R u85 Z1481 85),Z5831,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2587,Z6871,Z2587,Z2587⟩,Z3378⟩,⟨⟨(R Z799 u8 8),Z5026,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,Z6029,Z1606,Z1606⟩,⟨(R Z2805 u102 102),Z7053,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z5379 u36 36),Z1095,Z1095⟩,⟨Z2148,Z6364,Z2148,Z2148⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7400,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨(R u74 Z489 74),Z4712,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1307,Z5734,Z1307,Z1307⟩,⟨Z2385,Z6729,Z2385,Z2385⟩,⟨Z3274,(R Z7754 u111 111),Z3274,Z3274⟩⟩,⟨⟨Z691,(R (R (R Z4864 u8 8) u36 36) u72 72),Z691,Z691⟩,⟨Z1511,Z5852,Z1511,Z1511⟩,⟨(R u52 Z2649 52),Z6898,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3472⟩,⟨⟨(R u65 Z859 65),(R Z5078 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1655,Z6080,Z1655,Z1655⟩,⟨Z2850,Z7081,Z2850,Z2850⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4500,Z141,Z141⟩,⟨(R u88 Z1134 88),Z5432,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2224 44),Z6526,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z3144 121),Z7451,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),(R Z5764 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2441 44),Z6773,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3296,(R Z7846 u111 111),Z3296,Z3296⟩⟩,⟨⟨Z712,(R (R Z4886 u8 8) u72 72),Z712,Z712⟩,⟨Z1536,Z5870,Z1536,Z1536⟩,⟨(R u37 Z2706 37),(R Z6941 u111 111),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3603⟩,⟨⟨Z914,Z5165,Z914,Z914⟩,⟨(R Z1763 u102 102),Z6114,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u88 Z2894 88),Z7134,(R u88 Z2894 88),(R u88 Z2894 88)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4576 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1184 88),Z5493,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u37 Z2285 37),(R Z6656 u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3199,Z7520,Z3199,Z3199⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4782 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1422 91),(R Z5787 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2519 121),(R Z6801 u111 111),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3319⟩,⟨⟨Z758,(R (R Z4903 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1558 27),Z5986,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2771,Z6991,Z2771,Z2771⟩,Z3661⟩,⟨⟨(R u27 Z954 27),Z5214,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6168,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u121 Z2939 121),Z7301,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33504 ok33504)
