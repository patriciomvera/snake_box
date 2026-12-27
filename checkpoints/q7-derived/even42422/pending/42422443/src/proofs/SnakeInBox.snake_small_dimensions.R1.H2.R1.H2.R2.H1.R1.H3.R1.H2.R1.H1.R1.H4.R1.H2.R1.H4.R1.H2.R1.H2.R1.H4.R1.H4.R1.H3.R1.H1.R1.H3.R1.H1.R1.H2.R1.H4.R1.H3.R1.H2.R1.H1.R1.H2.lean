import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s39186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 1062970465587003460) (lf 57349)) (node (lf 15637815465) (lf 1144037463741677664) (lf 15637815465) (lf 15637815465)) (node (lf 7449747535) (lf 7084387492795500675124) (lf 7449747535) (lf 7449747535)) (node (lf 16040943843) (lf 135805256138832) (lf 16040943843) (lf 16040943843))) (node (node (lf 10109185075051545919507) (lf 3318163) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 11215908654132681343016) (lf 7084360458003596869660) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1794139) (lf 1080980471687053376) (lf 1794139) (lf 1794139)) (node (lf 1153054011731837104) (lf 891789697402585100) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 119859250954386) (lf 878288799225069596) (lf 119859250954386) (lf 119859250954386)) (node (lf 8120639529) (lf 6862963506918730334248) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 1135039062526099552) (lf 1843297) (lf 1843297)) (node (lf 8389615675) (lf 8191345242015231868948) (lf 8389615675) (lf 8389615675))) (node (node (lf 1335331) (lf 1135014320159031342) (lf 1335331) (lf 1335331)) (node (lf 4362477601) (lf 8264952087519248678956) (lf 4362477601) (lf 4362477601)) (node (lf 1099008066820260004) (lf 806241101060374560) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926620958785) (lf 1071946878650187812) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 8781713137456840015942) (lf 1409392645)) (node (lf 3020201997) (lf 1144052856904466556) (lf 3020201997) (lf 3020201997)) (node (lf 5839151123) (lf 7896161325630509187124) (lf 5839151123) (lf 5839151123)) (node (lf 132507057823949) (lf 6493920523659648335884) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339658901) (lf 3244397) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475564863656) (lf 954873082634993692) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1810525) (lf 1008922878186094676) (lf 1810525) (lf 1810525)) (node (lf 2056371) (lf 8781641047976964751372) (lf 2056371) (lf 2056371))) (node (node (lf 10537312397) (lf 878297595452440606) (lf 10537312397) (lf 10537312397)) (node (lf 16845889723) (lf 9150395800859894513704) (lf 16845889723) (lf 16845889723)) (node (lf 70925010313249) (lf 666609718650896396) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658067565) (lf 792721499911225376) (lf 8658067565) (lf 8658067565))) (node (node (lf 125905424130211) (lf 954870335869190202) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933327044768) (lf 1117002670294368300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 98417297096740) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751841) (lf 8707908128071660404772) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13490266247) (lf 3293509) (lf 8707863122861712195676) (lf 13490266247)) (node (lf 130304007577741) (lf 9150611964845915668504) (lf 130304007577741) (lf 130304007577741)) (node (lf 134155184283858) (lf 1080969476167958586) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826438324327) (lf 8191075021639542636556) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10671562903) (lf 3539315) (lf 10671562903) (lf 10671562903)) (node (lf 134702322458773) (lf 1080987066340999196) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709890928797) (lf 1117018065336205412) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114389) (lf 720657309608706068) (lf 16712114389) (lf 16712114389))) (node (node (lf 12819112095) (lf 954870334661230632) (lf 12819112095) (lf 12819112095)) (node (lf 8389140525) (lf 954873083440300072) (lf 8389140525) (lf 8389140525)) (node (lf 6913040483) (lf 76973800554508) (lf 6913040483) (lf 6913040483)) (node (lf 1153060609606910172) (lf 1153009474127560736) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6912598055) (lf 1116999922857476160) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 9150611975841031946284) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835916005) (lf 891811144321777712) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227907) (lf 999895880608383024) (lf 3227907) (lf 3227907)))) (node (node (node (lf 647215) (lf 3244369) (lf 647215) (lf 647215)) (node (lf 104465417232550) (lf 9150341751067296202780) (lf 104465417232550) (lf 104465417232550)) (node (lf 1108007568553853078) (lf 1080987068354265146) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762365821102) (lf 7305703363693911605260) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805780629) (lf 3211649) (lf 10805780629) (lf 10805780629)) (node (lf 1466519) (lf 7895981169550786134046) (lf 1466519) (lf 1466519)) (node (lf 69825364451415) (lf 9298194957620464107604) (lf 69825364451415) (lf 69825364451415)) (node (lf 2023639) (lf 9445525680646158417940) (lf 2023639) (lf 2023639))) (node (node (lf 88521357631641) (lf 1008913530458210348) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 9298194933431208296488) (lf 4228341791) (lf 4228341791)) (node (lf 64328208785445) (lf 806232304161914900) (lf 64328208785445) (lf 64328208785445)) (node (lf 140203773386943) (lf 8707863089876363362336) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10920940892388331929636) (lf 131955623100483) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1794253) (lf 9298023799943902789678) (lf 1794253) (lf 1794253)) (node (lf 136905372803241) (lf 135804584968260) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293455) (lf 8781713125362212110384) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3424553) (lf 1062971565098647620) (lf 548871)) (node (lf 7181131823) (lf 1135032463510175844) (lf 7181131823) (lf 7181131823)) (node (lf 647239) (lf 1080966177230372916) (lf 647239) (lf 647239)) (node (lf 68726792429613) (lf 135805658841168) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237139) (lf 3375461) (lf 1237139) (lf 1237139)) (node (lf 106114751783081) (lf 1080962877084827676) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087635) (lf 1080987068756918336) (lf 6376087635) (lf 6376087635)) (node (lf 111830139851395718072385586) (lf 8707754992490189996044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214830101) (lf 878297595318222876) (lf 2214830101) (lf 2214830101)) (node (lf 12416622745) (lf 8412490009113151242280) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 9372081019704308629600) (lf 53332690051105) (lf 53332690051105)) (node (lf 16980599019) (lf 9445723839029763080212) (lf 16980599019) (lf 16980599019))) (node (node (lf 1017911383462019235) (lf 109964250480692) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268019740704) (lf 8264979109117012951084) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029942616135) (lf 87968916733984) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680481138641207360) (lf 990882084149657636) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 1071977664975962192) (lf 4630683653)) (node (lf 7315234829) (lf 1080956279746527256) (lf 7315234829) (lf 7315234829)) (node (lf 14698602707) (lf 9298113875234985246772) (lf 14698602707) (lf 14698602707)) (node (lf 132507057627309) (lf 8117234002149041668108) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 810733705035423890) (lf 3162479) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 417811) (lf 1117002669220626460) (lf 417811) (lf 417811)) (node (lf 53332555767837) (lf 1117009269243183188) (lf 53332555767837) (lf 53332555767837)) (node (lf 2007157) (lf 8781650055176219508748) (lf 2007157) (lf 2007157))) (node (node (lf 121506840682645) (lf 109964250300446) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362559517) (lf 8264979106917989695528) (lf 4362559517) (lf 4362559517)) (node (lf 70925010214945) (lf 720652914179440652) (lf 70925010214945) (lf 70925010214945)) (node (lf 8389501021) (lf 8191147090228696973344) (lf 8389501021) (lf 8389501021))) (node (node (lf 99517413531813) (lf 1035935129162006586) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 9298113870836938735660) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 990890335318802468) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224555201) (lf 990888681219326000) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13423149190) (lf 3227975) (lf 9445777921807710224476) (lf 13423149190)) (node (lf 1062946280693858444) (lf 8264852999531353325596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184283796) (lf 1135017069743407162) (lf 134155184283796) (lf 134155184283796)) (node (lf 13503584176538449985582) (lf 9445453618654073847820) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 8486529180390187106332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717661) (lf 138554572865660) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549813) (lf 8707583860102396117012) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966579351) (lf 1035935127954047016) (lf 14966579351) (lf 14966579351)) (node (lf 8389042205) (lf 1117002670025932840) (lf 8389042205) (lf 8389042205)) (node (lf 15504007331) (lf 1112510063635562508) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 990879885126402080) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503532199) (lf 117661167542358) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 1144046258291195948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 135801497845808) (lf 132506789404873) (lf 132506789404873)) (node (lf 3514795) (lf 1153018270220681264) (lf 3514795) (lf 3514795)))) (node (node (node (lf 663565) (lf 3227993) (lf 663565) (lf 663565)) (node (lf 1071961176731410598) (lf 7084324429206577840156) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167513) (lf 8486529196882861523002) (lf 5839167513) (lf 5839167513)) (node (lf 141303419363565) (lf 8560081960708442816524) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 828750302635278484) (lf 878294296514854936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1368215) (lf 8264979101420431556638) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 9298276022413756923988) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8121032761) (lf 999880487445495828) (lf 8121032761) (lf 8121032761))) (node (node (lf 123705863954585) (lf 1116999921515298860) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341855) (lf 9298275998224501112872) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304034852) (lf 891811142442729492) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 9445881518900173848766) (lf 9445795903220870905888) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 97318121824421) (lf 1144030866671910996) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925327) (lf 1080980470479093806) (lf 1925327) (lf 1925327)) (node (lf 9150666052579047833768) (lf 130853897093188) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195157) (lf 999907975236206660) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162411) (lf 1153049056546455620) (lf 9518817198302440767492)) (node (lf 1342130966965354530) (lf 1135033563021803622) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966972615) (lf 1080969475765305396) (lf 14966972615) (lf 14966972615)) (node (lf 13429788191944845590572) (lf 1044956071842349148) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 8264979100320919928860) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832853203) (lf 1080989267780206656) (lf 14832853203) (lf 14832853203)) (node (lf 2007251) (lf 999876089399083020) (lf 2007251) (lf 2007251))) (node (node (lf 6241394717) (lf 963877533110681628) (lf 6241394717) (lf 6241394717)) (node (lf 16711688377) (lf 7822203205952626606120) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 1144046262049292388) (lf 70925010329681) (lf 70925010329681)) (node (lf 17114816731) (lf 738678304382681120) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528894308389) (lf 1026927929504596020) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288670369) (lf 8265006130714777223212) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 990890335050367008) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002305) (lf 1071946878650286116) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 1071978764487606352) (lf 4764917767)) (node (lf 7315267629) (lf 1008916277895102488) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 9298167918430513791028) (lf 1744981) (lf 1744981)) (node (lf 139104127393965) (lf 8781316788803793485836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087519273109) (lf 3309935) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1466515) (lf 1080980469271134236) (lf 1466515) (lf 1466515)) (node (lf 12839366271999406669852) (lf 131955758268502) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121131061) (lf 9445777877827245113356) (lf 8121131061) (lf 8121131061))) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 8389091381) (lf 9297996775047603634216) (lf 8389091381) (lf 8389091381)) (node (lf 141302345490593) (lf 806241099718197260) (lf 141302345490593) (lf 141302345490593)) (node (lf 139105067180253) (lf 9445525687243228184608) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 810742502202319010) (lf 1144021520219095098) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1459212463387459588) (lf 9371909854331165917228) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 57731273498665) (lf 1044933530847346724) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303419248833) (lf 1071953475719954480) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 3020136461) (lf 3162443) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 6641584557038233780252) (lf 1433647) (lf 1433647)) (node (lf 6376054855) (lf 1080980471284400186) (lf 6376054855) (lf 6376054855)) (node (lf 132507192058031) (lf 738667310071709708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 9150620974244193681436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 9150548947436481200212) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9298276040562678857908) (lf 8117306064141126238228) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2214846493) (lf 1144021519011135528) (lf 2214846493) (lf 2214846493)) (node (lf 11658900732827557789724) (lf 9150539916047970631720) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 59930162520101) (lf 1044933529236733964) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358985967) (lf 1071944679627030560) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15503581351) (lf 16107765955) (lf 15503581351) (lf 15503581351)) (node (lf 647235) (lf 7822230230848925761582) (lf 647235) (lf 647235)) (node (lf 128108608430249) (lf 1062947930162167856) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195149) (lf 8781641067768174051376) (lf 3195149) (lf 3195149)))) (node (node (node (lf 3288604685) (lf 3178845) (lf 3288604685) (lf 3288604685)) (node (lf 3288719405) (lf 1080958479038251036) (lf 3288719405) (lf 3288719405)) (node (lf 8120967253) (lf 9298194943326812946490) (lf 8120967253) (lf 8120967253)) (node (lf 141303419363505) (lf 891789696731480076) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550643859) (lf 109964250251288) (lf 12550643859) (lf 12550643859)) (node (lf 1515577) (lf 8412679154799943008286) (lf 1515577) (lf 1515577)) (node (lf 140202833862815) (lf 1080989269256601686) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153058410315284712) (lf 891794095449096212) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123708011454621) (lf 878307492130979886) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114341567) (lf 8264925065921484406828) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 135799618797588) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841377) (lf 8117360116132747804708) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15637749927) (lf 1117010368419266646) (lf 15637749927) (lf 15637749927)) (node (lf 1053962173398220994) (lf 1080987067548958766) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 893035) (lf 135802974240838) (lf 893035) (lf 893035)) (node (lf 3227927) (lf 120952453726276) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1062958370958999622) (lf 1335443)) (node (lf 401453) (lf 139654083887171) (lf 401453) (lf 401453)) (node (lf 184724396580942) (lf 1026930678283665460) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127639781) (lf 1071978769118249054) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8855301943827497320616) (lf 1080969474154692636) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846151899) (lf 1135039060378615872) (lf 16846151899) (lf 16846151899)) (node (lf 2023635) (lf 1152998479011381260) (lf 2023635) (lf 2023635))) (node (node (lf 6241361933) (lf 1135014318951071772) (lf 6241361933) (lf 6241361933)) (node (lf 9150449853405299277976) (lf 9150368779262130241576) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838173) (lf 1144050660901109880) (lf 8657838173) (lf 8657838173)) (node (lf 2072701) (lf 8191093047033168429088) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044026257412) (lf 1135014320561684532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194036617376) (lf 9371810775139363586092) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407277777095) (lf 1062947929088426016) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358904033) (lf 8707854084876131860516) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 1153049056546455632) (lf 13355901063)) (node (lf 59926403915789) (lf 9150539907251877609496) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704818709) (lf 1117024661063794740) (lf 5704818709) (lf 5704818709)) (node (lf 9298240007368015970476) (lf 720652910756888588) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838659603) (lf 3391859) (lf 5838659603) (lf 5838659603)) (node (lf 7852171301) (lf 8265105201110486532124) (lf 7852171301) (lf 7852171301)) (node (lf 123709890978005) (lf 1117015866312949856) (lf 123709890978005) (lf 123709890978005)) (node (lf 7852564533) (lf 6051252713483388846100) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375596055) (lf 878300894658461736) (lf 6375596055) (lf 6375596055)) (node (lf 4362510381) (lf 8486367057400671240232) (lf 4362510381) (lf 4362510381)) (node (lf 1153045214564941984) (lf 891811141905858572) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664527069) (lf 999887084515262496) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1026919682631073957) (lf 1008913531800387648) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12027736550504854511682) (lf 9298167914032467279916) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621353597059760168) (lf 1071955128611618852) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 9482770506746634698944) (lf 8191246178216592326704) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13691617421) (lf 3293515) (lf 13691617421) (lf 13691617421)) (node (lf 516143) (lf 8264898035527627112476) (lf 516143) (lf 516143)) (node (lf 122609976533143) (lf 8265105217603160948794) (lf 122609976533143) (lf 122609976533143)) (node (lf 131407143362735) (lf 8707601870102859120652) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10330428900450345598996) (lf 3383707) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 9298275991627431346204) (lf 1515671) (lf 1515671)) (node (lf 69825498701915) (lf 9298167936022699835476) (lf 69825498701915) (lf 69825498701915)) (node (lf 974935) (lf 792714902841458708) (lf 974935) (lf 974935))) (node (node (lf 4362346521) (lf 878307491996762156) (lf 4362346521) (lf 4362346521)) (node (lf 4362592303) (lf 1080987067146305576) (lf 4362592303) (lf 4362592303)) (node (lf 57731139018789) (lf 1071955127001006092) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358756543) (lf 8707854082677108604960) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 57727112241189) (lf 963886881576763476) (lf 57727112241189) (lf 57727112241189)) (node (lf 876635) (lf 9150422825756193669166) (lf 876635) (lf 876635)) (node (lf 136904835899593) (lf 16576544836) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326221) (lf 8781650074967428808752) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1225023082331373580) (lf 3293533) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 35737416605737) (lf 1080959578549895196) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549291054145634328) (lf 954873085050912832) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141303419314353) (lf 1044912086343778316) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14698373279) (lf 131954482806808) (lf 14698373279) (lf 14698373279)) (node (lf 4362543145) (lf 1135039058096914462) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 9298185957018279116896) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1153058410315186360) (lf 1044916484390387732) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8265006124671624773784) (lf 1026927929101942830) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819226783) (lf 9371729710346070769708) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611234) (lf 1062947928283119636) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023611969) (lf 90165322743844) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 12416524453) (lf 1035951072684589152) (lf 12416524453) (lf 12416524453)) (node (lf 129757137707148) (lf 1080990366083891246) (lf 129757137707148) (lf 129757137707148)) (node (lf 876643) (lf 120954265763920) (lf 876643) (lf 876643)) (node (lf 3277089) (lf 130849266335812) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 1071977664975962180) (lf 155653)) (node (lf 15637881001) (lf 1035953271707844708) (lf 15637881001) (lf 15637881001)) (node (lf 663631) (lf 900822192135553076) (lf 663631) (lf 663631)) (node (lf 16846282987) (lf 129754385449040) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 900818891990007836) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376104027) (lf 9150539929242110165056) (lf 6376104027) (lf 6376104027)) (node (lf 1153054011731804336) (lf 8117459182130410602508) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 119859250970770) (lf 878294296783290396) (lf 119859250970770) (lf 119859250970770)) (node (lf 8120639513) (lf 7084324435803647606824) (lf 8120639513) (lf 8120639513)) (node (lf 6510338141) (lf 1144046261780856928) (lf 6510338141) (lf 6510338141)) (node (lf 8523833435) (lf 8560280123490093989908) (lf 8523833435) (lf 8523833435))) (node (node (lf 303139) (lf 1144021519413788718) (lf 303139) (lf 303139)) (node (lf 8657575985) (lf 8412526040109193527340) (lf 8657575985) (lf 8657575985)) (node (lf 1099008067021611172) (lf 1112485875721568288) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 14167680482238421467232) (lf 891802891542118436) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 2483134469) (lf 3473717) (lf 999920069864292432) (lf 2483134469)) (node (lf 7315234853) (lf 1080949682676662296) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 8265096207105371308084) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 666609715228344332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525703317) (lf 3260781) (lf 117108525703317) (lf 117108525703317)) (node (lf 434227) (lf 1008916278163537948) (lf 434227) (lf 434227)) (node (lf 53332555817045) (lf 1026937276695609428) (lf 53332555817045) (lf 53332555817045)) (node (lf 1859763) (lf 9445723834631716569100) (lf 1859763) (lf 1859763))) (node (node (lf 14832345237) (lf 878300893987373086) (lf 14832345237) (lf 14832345237)) (node (lf 137451705688242) (lf 9297969753449839362088) (lf 137451705688242) (lf 137451705688242)) (node (lf 8657838161) (lf 1112470481216372748) (lf 8657838161) (lf 8657838161)) (node (lf 8658067549) (lf 7305703374689027883040) (lf 8658067549) (lf 8658067549))) (node (node (lf 99517413499043) (lf 963877535123947578) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027619828400288) (lf 8265096202707324796972) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9076870068535266394310) (lf 891811143516471332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751809) (lf 8781713118765142343716) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13490266265) (lf 3342661) (lf 9445732885811436437596) (lf 13490266265)) (node (lf 130303739076749) (lf 1135039057694261272) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960574963860) (lf 9298023806540972556346) (lf 120960574963860) (lf 120960574963860)) (node (lf 69826438291503) (lf 8560009903114404757516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893319) (lf 3252619) (lf 10268893319) (lf 10268893319)) (node (lf 828761849185206420) (lf 9150593952646429409308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139103322218701) (lf 131956832010342) (lf 139103322218701) (lf 139103322218701)) (node (lf 16712114357) (lf 8117288049742616723476) (lf 16712114357) (lf 16712114357))) (node (node (lf 14966595743) (lf 963877533915988008) (lf 14966595743) (lf 14966595743)) (node (lf 8389140509) (lf 1026930677478359080) (lf 8389140509) (lf 8389140509)) (node (lf 15504023779) (lf 135799081926668) (lf 15504023779) (lf 15504023779)) (node (lf 1139548161054703836) (lf 891800692518862880) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11342766243) (lf 1135014321366990912) (lf 11342766243) (lf 11342766243)) (node (lf 127007083520135) (lf 9298185928430976794668) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608659657) (lf 96762392371248) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293443) (lf 1044931877553176624) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1216014783430770694) (lf 3260753) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1071961176731410598) (lf 9297915703657241051164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 9076798001593970114710) (lf 9150593969139103825978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372026984762097385646) (lf 792710505600253964) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 101715631349909) (lf 3277185) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 8264916051025648255006) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 1117024663211278420) (lf 69825364418591) (lf 69825364418591)) (node (lf 2039929) (lf 891794094777991188) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910173) (lf 1026927928967725100) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 1117024660258488360) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 806234503185203220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099734106334) (lf 9445732852826087604256) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10920940896786378440740) (lf 131955624009812) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925325) (lf 954873083842953262) (lf 1925325) (lf 1925325)) (node (lf 132506789159081) (lf 127555362160708) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375377) (lf 9445795912016963928112) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 286739) (lf 3457321) (lf 1153043558988234820) (lf 286739)) (node (lf 1342104577880981538) (lf 1144039662764933220) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449862223) (lf 9297996781644673400884) (lf 7449862223) (lf 7449862223)) (node (lf 1639378441399517284) (lf 140749501890640) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1728659) (lf 3391845) (lf 1728659) (lf 1728659)) (node (lf 132503030849705) (lf 7084387479601361141788) (lf 132503030849705) (lf 132503030849705)) (node (lf 8255168603) (lf 9150593972437638709312) (lf 8255168603) (lf 8255168603)) (node (lf 2023669) (lf 8781541968785162420236) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521685) (lf 878304192388087836) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 8486276985408123666472) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 1080990369707769956) (lf 6510338129) (lf 6510338129)) (node (lf 16980599003) (lf 9445732846229017837588) (lf 16980599003) (lf 16980599003))) (node (node (lf 1351717) (lf 954870335466537012) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 8412553061706957799468) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616103) (lf 135800424005664) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304359002361) (lf 999889283538616356) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630814725) (lf 3473719) (lf 1153042459476590672) (lf 4630814725)) (node (lf 3288703013) (lf 9371720692151699734552) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 9371900851529957670964) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590605) (lf 8191020978444014092300) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954848893111279762) (lf 3211631) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1482931) (lf 1135017067730141212) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 1135023667752697940) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389599349) (lf 9445732841830971326476) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506840682637) (lf 1008913529518686238) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140539) (lf 8412553059507934543912) (lf 8389140539) (lf 8389140539)) (node (lf 106390194929471084095471648) (lf 1112477078286237708) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658419804) (lf 8560081971703559094304) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125905692598437) (lf 131954483085370) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 9371900847131911159852) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 1112510065246175268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303956250849) (lf 999895880608284720) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 109962438312070) (lf 3260743) (lf 9445795936206219739228) (lf 109962438312070)) (node (lf 129754184654988) (lf 8412426952121298173980) (lf 129754184654988) (lf 129754184654988)) (node (lf 1761367) (lf 8265096210403906191418) (lf 1761367) (lf 1761367)) (node (lf 13503584176538181550126) (lf 6493992581253686394892) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671546503) (lf 3473785) (lf 10671546503) (lf 10671546503)) (node (lf 1098977826827436180) (lf 9150611967044938924060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9298167940976811344076) (lf 139654084493438) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16443547861) (lf 6493992585651732906004) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966841503) (lf 131954482937896) (lf 14966841503) (lf 14966841503)) (node (lf 8388976669) (lf 8265096200508301541416) (lf 8388976669) (lf 8388976669)) (node (lf 8634112179769926238370) (lf 999897532962947084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711704186634747998) (lf 999887084515360800) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11745419427) (lf 123158725681248) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 9298276000423524368428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 990890336124108848) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 8191345257408394657840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 401441) (lf 3277145) (lf 401441) (lf 401441)) (node (lf 130854635823270) (lf 900814493943431196) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967255) (lf 9150611983537613340730) (lf 8120967255) (lf 8120967255)) (node (lf 132507192107185) (lf 8707655913298387664908) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671595667) (lf 878296495538143256) (lf 10671595667) (lf 10671595667)) (node (lf 2023591) (lf 1035937876062027806) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424395685918) (lf 9372081013107238862932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 113643749955258445950943288) (lf 1044916484390289428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123708011454623) (lf 1135014320024813612) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 9372080988917983051816) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132963) (lf 81369229582356) (lf 130307766132963) (lf 130307766132963)) (node (lf 9408965512754617893054) (lf 792723698934480932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342766245) (lf 1008923977362178134) (lf 11342766245) (lf 11342766245)) (node (lf 1794243) (lf 9150539919346505515054) (lf 1794243) (lf 1794243)) (node (lf 9150666052578913616040) (lf 135805658841156) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227925) (lf 1044943972181000260) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 990900775847329862) (lf 1204359)) (node (lf 1342130966965370914) (lf 1144040762276560998) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040714439) (lf 9298023803242437673012) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399468076) (lf 1062970470351863900) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 8412553052910864777244) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846135515) (lf 9150611986836148224064) (lf 16846135515) (lf 16846135515)) (node (lf 2007219) (lf 1044912086343876620) (lf 2007219) (lf 2007219))) (node (node (lf 1946329101) (lf 1008913529384468508) (lf 1946329101) (lf 1946329101)) (node (lf 12416524441) (lf 8412499016312405999656) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 9298276031209849946212) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114816699) (lf 7305649331493499338784) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894341157) (lf 1035935128759353396) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 1080969475228434476) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798886) (lf 1112510064977739808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969585) (lf 1153011673150914596) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1237127) (lf 3440961) (lf 1153043558988234832) (lf 1237127)) (node (lf 59926672416781) (lf 1117002668952191000) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933445) (lf 9371954894725486215220) (lf 5704933445) (lf 5704933445)) (node (lf 9298240007368016167116) (lf 9445399575458545303564) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 9150539909450900865052) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 1117010368754810966) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389566565) (lf 8781713105571002810380) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165847) (lf 1135014319085289502) (lf 52229017165847) (lf 52229017165847)) (node (lf 3959791645) (lf 7822284270745919422504) (lf 3959791645) (lf 3959791645)) (node (lf 141302345474209) (lf 1112485874379390988) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224719085) (lf 891800691847757856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1026915284316102818) (lf 109964250579008) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1459221259480481796) (lf 8412724198492798189612) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500754985) (lf 1044925281490239524) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506747171700960) (lf 1153018270220582960) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1206988891270258692) (lf 3195211) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 401455) (lf 6862945485923151052828) (lf 401455) (lf 401455)) (node (lf 5839052823) (lf 9150539925943575281722) (lf 5839052823) (lf 5839052823)) (node (lf 140203907735727) (lf 8117306059743079727116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 1117024659453181980) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 8412724220483030745172) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 991351) (lf 8191093040436098662420) (lf 991351) (lf 991351))) (node (node (lf 4362346527) (lf 878297596391964716) (lf 4362346527) (lf 4362346527)) (node (lf 11658900736126092673052) (lf 9298113868637915480104) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 55531981545509) (lf 1112516660705427468) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358985951) (lf 1153009474127659040) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15503515783) (lf 136352865214584) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 8264952088618760306734) (lf 745551) (lf 745551)) (node (lf 136905372803301) (lf 1071955129416925232) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 9445723854422925869104) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5436088333) (lf 3195229) (lf 5436088333) (lf 5436088333)) (node (lf 35737416622121) (lf 9150359765465805717532) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510256153) (lf 1117024661466447930) (lf 6510256153) (lf 6510256153)) (node (lf 141303419347177) (lf 76971183210508) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14698127507) (lf 954870333587488792) (lf 14698127507) (lf 14698127507)) (node (lf 3825639465) (lf 1080987066475216926) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 9150611998930776129622) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445854497302812360888) (lf 8117459186528457113620) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454617) (lf 109964250431534) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325103) (lf 8412499018511429255212) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 990890334245060628) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841345) (lf 8191147092427720228900) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 101716705222821) (lf 1135024766928781398) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906611405) (lf 9150593962542034059310) (lf 15906611405) (lf 15906611405)) (node (lf 7449960547) (lf 990900781685899334) (lf 7449960547) (lf 7449960547)) (node (lf 3424537) (lf 122052099571780) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597587) (lf 3326251) (lf 1071965570347958342) (lf 1597587)) (node (lf 3288702989) (lf 139654084452478) (lf 3288702989) (lf 3288702989)) (node (lf 1728595) (lf 1035937877538422836) (lf 1728595) (lf 1728595)) (node (lf 130307900350637) (lf 1153051258992459884) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 83418980840616371454885892) (lf 3309929) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1080961229026328744) (lf 9150449837458353291292) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1827035) (lf 1144046259633373248) (lf 1827035) (lf 1827035)) (node (lf 2023603) (lf 8191345237617185357836) (lf 2023603) (lf 2023603))) (node (node (lf 10805813397) (lf 1144021518205829148) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 6862999535715749363752) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 1144052859924365436) (lf 6510321697) (lf 6510321697)) (node (lf 8389615725) (lf 8560027928508030550048) (lf 8389615725) (lf 8389615725))) (node (node (lf 88255274414894044227608580) (lf 1144021519816441908) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231119024) (lf 1026930677746794540) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777063) (lf 1112518861070893088) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358904001) (lf 8781641061171104284708) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 1071986461069115472) (lf 13356032135)) (node (lf 7315234829) (lf 8265105198911463276568) (lf 7315234829) (lf 7315234829)) (node (lf 51132995510293) (lf 1135039059573309492) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298226494919463764140) (lf 7305631306099873546252) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838725143) (lf 3424627) (lf 5838725143) (lf 5838725143)) (node (lf 93091568007182266614972436) (lf 9150548916650155622428) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218715) (lf 1135030264822464608) (lf 139103322218715) (lf 139103322218715)) (node (lf 7852433461) (lf 6493974571253223391252) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375858207) (lf 878304193193394216) (lf 6375858207) (lf 6375858207)) (node (lf 4362510365) (lf 1080969474959999016) (lf 4362510365) (lf 4362510365)) (node (lf 1153045214564941984) (lf 1112497969007476748) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131228) (lf 1044923081460056096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 1026927930309902400) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 9371954890327439704108) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311464) (lf 1153019921904435236) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 9482770504547611443392) (lf 8707755012281399296048) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 112161730035853) (lf 3342667) (lf 112161730035853) (lf 112161730035853)) (node (lf 909359) (lf 8412471988117571960860) (lf 909359) (lf 909359)) (node (lf 1108007568553951430) (lf 9150548933142830039098) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372026984762366017742) (lf 8781388846397831544844) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520954929301) (lf 3408255) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023609) (lf 9372062967922403770396) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 1080989269122383956) (lf 69825498701911) (lf 69825498701911)) (node (lf 2040055) (lf 792714903646765076) (lf 2040055) (lf 2040055))) (node (node (lf 6509830169) (lf 109964250415148) (lf 6509830169) (lf 6509830169)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918533) (lf 1112519959240359948) (lf 64328745918533) (lf 64328745918533)) (node (lf 140204578824415) (lf 8781641058972081029152) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 57727649128485) (lf 1008922871206674499) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486246157188972610) (lf 9297996778346138517550) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136904835899561) (lf 120958292295748) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162383) (lf 9445732861622180626480) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 9150368772665060474908) (lf 3288703017) (lf 3288703017)) (node (lf 1549304248285167640) (lf 131954818678848) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1153054011731837160) (lf 1062926485121695756) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 102265185861778) (lf 1116999920173121560) (lf 102265185861778) (lf 102265185861778)) (node (lf 4362543129) (lf 1144046257351671838) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161129118) (lf 1080990369439334496) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2056315) (lf 1062930883168305172) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079196) (lf 1035935128356700206) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325167) (lf 6862999537914772619308) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 1112518860265586708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889590881) (lf 990882084149559332) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15637749925) (lf 131956429316192) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 1135039059170656302) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 135804450734160) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 140746078945348) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3375401) (lf 1153042459476590660) (lf 286725)) (node (lf 8560118009301034123428) (lf 131956697751652) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6375989319) (lf 7822257255745224917044) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 135805524607056) (lf 1941613) (lf 1941613))) (node (node (lf 1220755) (lf 3490145) (lf 1220755) (lf 1220755)) (node (lf 106114751783085) (lf 7822230220953321111580) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869907) (lf 9298113881832055013440) (lf 6241869907) (lf 6241869907)) (node (lf 1153054011597586608) (lf 8191246158425383026700) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1286173) (lf 878296495806578716) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 7822194198753371848744) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 9298276029010826690656) (lf 53332690051153) (lf 53332690051153)) (node (lf 8523833403) (lf 8707854076080038838292) (lf 8523833403) (lf 8523833403))) (node (node (lf 11208532131) (lf 878304193998700596) (lf 11208532131) (lf 11208532131)) (node (lf 8657575969) (lf 9297969755648862617644) (lf 8657575969) (lf 8657575969)) (node (lf 1892455) (lf 87965494042656) (lf 1892455) (lf 1892455)) (node (lf 14167680482238421270592) (lf 8117459195324550135844) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 1044956066809086032) (lf 4630618117)) (node (lf 368653) (lf 6641584554839210524696) (lf 368653) (lf 368653)) (node (lf 14698586323) (lf 8412670159695316156468) (lf 14698586323) (lf 14698586323)) (node (lf 139104396091597) (lf 7305577262904345001996) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136316053) (lf 3309933) (lf 117110136316053) (lf 117110136316053)) (node (lf 483379) (lf 1035937875927810076) (lf 483379) (lf 483379)) (node (lf 68725718605853) (lf 1035944475950366804) (lf 68725718605853) (lf 68725718605853)) (node (lf 1728691) (lf 8560289126291302236172) (lf 1728691) (lf 1728691))) (node (node (lf 14832345229) (lf 878304192522305566) (lf 14832345229) (lf 14832345229)) (node (lf 4362559541) (lf 7084387486198430908456) (lf 4362559541) (lf 4362559541)) (node (lf 6510223393) (lf 720652909616037900) (lf 6510223393) (lf 6510223393)) (node (lf 68727329366109) (lf 792721500716531744) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125905692565667) (lf 1008913531397734458) (lf 125905692565667) (lf 125905692565667)) (node (lf 565315) (lf 8412670155297269645356) (lf 565315) (lf 565315)) (node (lf 9076870068535266394278) (lf 98417297195044) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224686305) (lf 891809487940780080) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11275534470) (lf 3162439) (lf 8707908158857985982556) (lf 11275534470)) (node (lf 96768634421388) (lf 7822131141761518780444) (lf 96768634421388) (lf 96768634421388)) (node (lf 134154714497172) (lf 954873084648259642) (lf 134154714497172) (lf 134154714497172)) (node (lf 13503584176538450182222) (lf 8707583855704349605900) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429659287) (lf 3375481) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319140) (lf 9298167905236374257692) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218653) (lf 1117019164847833190) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549861) (lf 8191075026037589147668) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 1008913530189774888) (lf 122606352326807) (lf 122606352326807)) (node (lf 3557138461) (lf 1035937876733116456) (lf 3557138461) (lf 3557138461)) (node (lf 15369789603) (lf 990868890009886732) (lf 15369789603) (lf 15369789603)) (node (lf 1153060609204256988) (lf 8117459193125526880288) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 11745435815) (lf 1144021520621748288) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 1080990365949673516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659625) (lf 98418102501424) (lf 128108608659625) (lf 128108608659625)) (node (lf 3318163) (lf 1062946276331094064) (lf 3318163) (lf 3318163)))) (node (node (node (lf 270349) (lf 3293521) (lf 270349) (lf 270349)) (node (lf 130853696299174) (lf 6641602571436743295004) (lf 130853696299174) (lf 130853696299174)) (node (lf 6510272597) (lf 9298167921729048674362) (lf 6510272597) (lf 6510272597)) (node (lf 9372022478413690945710) (lf 8117360102938608271372) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416393365) (lf 3309953) (lf 12416393365) (lf 12416393365)) (node (lf 1564823) (lf 9371720695450234617886) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186958) (lf 1135039061720793172) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8121131113) (lf 81369229721620) (lf 8121131113) (lf 8121131113))) (node (node (lf 123705863954589) (lf 1035935128222482476) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228243487) (lf 1135039058768003112) (lf 4228243487) (lf 4228243487)) (node (lf 107598382910851810972958756) (lf 806241100255068180) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 9445881521099734106302) (lf 8707908125872637149216) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10920940896786848227366) (lf 1117009268907638868) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1695939) (lf 8265096203806836424750) (lf 1695939) (lf 1695939)) (node (lf 136904835670185) (lf 129754385449028) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440913) (lf 108857020432452) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 548883) (lf 3506473) (lf 1062977062656868420) (lf 548883)) (node (lf 1342130966160048162) (lf 131956831969382) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 778319) (lf 7822284277342989189172) (lf 778319) (lf 778319)) (node (lf 1639370194860933164) (lf 140754065293392) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 900822190524940316) (lf 132504104607919) (lf 132504104607919)) (node (lf 12765696389844770185298) (lf 9298167925027583557696) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2056437) (lf 9445624755439914237964) (lf 2056437) (lf 2056437))) (node (node (lf 2214830093) (lf 878307490923020316) (lf 2214830093) (lf 2214830093)) (node (lf 12953526441) (lf 1080958479843557416) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 1117024664285020260) (lf 8657838175) (lf 8657838175)) (node (lf 16980598971) (lf 9445777882225291624468) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 963877534721294388) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 9150422824656682041388) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273252903) (lf 98417028759584) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002353) (lf 1044925280483409956) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1105927) (lf 3309885) (lf 1044957166320730192) (lf 1105927)) (node (lf 59926672416805) (lf 9298023787849274884120) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 1080981570393391156) (lf 14698569875) (lf 14698569875)) (node (lf 139104127590573) (lf 8559955859918876213260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087250813074) (lf 3244399) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1532083) (lf 8265096193911231774748) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 1008923977697722454) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121131109) (lf 8707908114877520871436) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572181645) (lf 1035935127282958366) (lf 121506572181645) (lf 121506572181645)) (node (lf 3959857197) (lf 1080966176425066536) (lf 3959857197) (lf 3959857197)) (node (lf 141302345490653) (lf 806234502648332300) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224768237) (lf 8707655924293503942688) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125906229469349) (lf 1116999922454822970) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 8265105209906579554348) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 999897534573559844) (lf 1908841) (lf 1908841)) (node (lf 141303956250817) (lf 1044931877553078320) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13423149208) (lf 3293511) (lf 9445795937305731367006) (lf 13423149208)) (node (lf 129753983254668) (lf 9150296715071022415900) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376054867) (lf 8412670162993851039802) (lf 6376054867) (lf 6376054867)) (node (lf 110621361574202983892762670) (lf 738667309266403340) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429708439) (lf 3539321) (lf 14429708439) (lf 14429708439)) (node (lf 466983) (lf 9298185919634883772444) (lf 466983) (lf 466983)) (node (lf 8265136760400524181660) (lf 8265105231896812109908) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16443547829) (lf 738671707312914452) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581619609750) (lf 1116999921246863400) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11658630516849915559964) (lf 8412670153098246389800) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1876069) (lf 1112511163147206668) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747966) (lf 1044923081460154400) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503515811) (lf 125357748936804) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 9372062976718496792620) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 999897535378866224) (lf 136904835915977) (lf 136904835915977)) (node (lf 3383707) (lf 8560280138883256778800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 663585) (lf 3391835) (lf 663585) (lf 663585)) (node (lf 1450033) (lf 8412490002516081475612) (lf 1450033) (lf 1450033)) (node (lf 6510272537) (lf 9298185936127558189114) (lf 6510272537) (lf 6510272537)) (node (lf 141303419363561) (lf 8781442889593360089100) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550660253) (lf 878297595049787416) (lf 12550660253) (lf 12550660253)) (node (lf 2023575) (lf 8265096195010743402526) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 9150593984532266614870) (lf 140202833862871) (lf 140202833862871)) (node (lf 141303956283625) (lf 1062930883168206868) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 106113677893785) (lf 1144021519279570988) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 900815594528817196) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425509) (lf 98416223453204) (lf 128108474425509) (lf 128108474425509)) (node (lf 2105473) (lf 7305703376888051138596) (lf 2105473) (lf 2105473))) (node (node (lf 128104447402149) (lf 1035945575126450262) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925315) (lf 9298113871936450363438) (lf 1925315) (lf 1925315)) (node (lf 1925227) (lf 140749501890628) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 1062958370958917700) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 999907975236288582) (lf 1335431)) (node (lf 1417261) (lf 136355549569144) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 954873084245606452) (lf 16040845519) (lf 16040845519)) (node (lf 132507057873125) (lf 1071977669606621276) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 83418980732527781374738436) (lf 3457383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607913) (lf 9150422815860589019164) (lf 132504104607913) (lf 132504104607913)) (node (lf 1810651) (lf 1080990367291850816) (lf 1810651) (lf 1810651)) (node (lf 2056439) (lf 1062926485121794060) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 131954482839580) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622825) (lf 8486285992607378423848) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 1117024664419237990) (lf 70925010329633) (lf 70925010329633)) (node (lf 16846250171) (lf 738678305187987488) (lf 16846250171) (lf 16846250171))) (node (node (lf 88253503491431971867082756) (lf 131954483036212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695649) (lf 9150449846254446313516) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214755541699262988326) (lf 1112516662047604768) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969569) (lf 8191345250811324891172) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1368199) (lf 3522881) (lf 1062977062656868432) (lf 1368199)) (node (lf 3020201997) (lf 7896161310237346398232) (lf 3020201997) (lf 3020201997)) (node (lf 6241820741) (lf 1080989266974900276) (lf 6241820741) (lf 6241820741)) (node (lf 9298240007368016167084) (lf 6051252709085342334988) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080579607) (lf 3482023) (lf 2080579607) (lf 2080579607)) (node (lf 3825639461) (lf 9298113862040845713436) (lf 3825639461) (lf 3825639461)) (node (lf 12839492372788973043740) (lf 1026943873765376096) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389566549) (lf 9445795892225754628108) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228128799) (lf 878296496611885096) (lf 4228128799) (lf 4228128799)) (node (lf 8389091373) (lf 8265006128515753967656) (lf 8389091373) (lf 8389091373)) (node (lf 140752589668572) (lf 98415686483980) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719069) (lf 87966299488288) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1026919682362613922) (lf 954870336271843392) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 11953940565910645915652) (lf 1080987067414741036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500738601) (lf 1112516662316040228) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770506747171700928) (lf 891809488611885104) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 11544002701) (lf 3244363) (lf 11544002701) (lf 11544002701)) (node (lf 7449485359) (lf 7084306414808068325404) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 9298113878533520130106) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773485231) (lf 8191093036038052151308) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143619768341) (lf 3416479) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564857) (lf 1135039057962696732) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 1080987070099095636) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1040503) (lf 8560027921910960783380) (lf 1040503) (lf 1040503))) (node (node (lf 6509830175) (lf 878300894926897196) (lf 6509830175) (lf 6509830175)) (node (lf 1564735) (lf 9371900844932887904296) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 1062947927746248716) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358887647) (lf 8191345248612301635616) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8486285992611741450374) (lf 138551888470140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 9297969756748374245422) (lf 876623) (lf 876623)) (node (lf 132506789388489) (lf 108863664209988) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260685) (lf 8560289146082511536176) (lf 3260685) (lf 3260685)))) (node (node (node (lf 5436219405) (lf 3244381) (lf 5436219405) (lf 5436219405)) (node (lf 3288719401) (lf 8264925057125391384604) (lf 3288719401) (lf 3288719401)) (node (lf 8120868889) (lf 1135039059975962682) (lf 8120868889) (lf 8120868889)) (node (lf 132507057856689) (lf 990868890010025996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550660243) (lf 963877532842246168) (lf 12550660243) (lf 12550660243)) (node (lf 3825639449) (lf 9298167906335885885470) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 1080989269927690336) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153058410315284664) (lf 990873288056635412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 864779649745649816) (lf 963877534318641198) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325087) (lf 1080959579623637036) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644005) (lf 999897533499818004) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023808609) (lf 8560081973902582349860) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11879653541) (lf 1144031966183538774) (lf 11879653541) (lf 11879653541)) (node (lf 14832738445) (lf 9298167915131978907694) (lf 14832738445) (lf 14832738445)) (node (lf 8255299691) (lf 120952453726259) (lf 8255299691) (lf 8255299691)) (node (lf 3490073) (lf 127550328799300) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1153030364848586822) (lf 1597603)) (node (lf 7315267629) (lf 1135043458626453624) (lf 7315267629) (lf 7315267629)) (node (lf 5839167571) (lf 131954818580532) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 5903624713299868942348) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980840616371656237060) (lf 3178861) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080969475564880044) (lf 9298023790048298139676) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794259) (lf 9298276011418640646208) (lf 1794259) (lf 1794259)) (node (lf 2056419) (lf 8560280119092047478796) (lf 2056419) (lf 2056419))) (node (node (lf 10805813389) (lf 878294296917508126) (lf 10805813389) (lf 10805813389)) (node (lf 516155) (lf 7084360464600666636328) (lf 516155) (lf 516155)) (node (lf 70925010313297) (lf 666609714087493644) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889558125) (lf 8707601881097975398432) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 95119098552483) (lf 878307492936286266) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231119008) (lf 1035937877001551916) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608413863) (lf 792723697793630244) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358772929) (lf 9445723847825856102436) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11342651527) (lf 3227973) (lf 1153051255569743952) (lf 11342651527)) (node (lf 97318390243469) (lf 9150548914451132366872) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 1144046258828066868) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298240007367613317292) (lf 720652911562194956) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84023517438318590189256710) (lf 3473779) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 9371909845535072895004) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890928845) (lf 1035953272043389028) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980582645) (lf 720657308803399700) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613844549654) (lf 878307491728326696) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8389140533) (lf 9150449844055423057960) (lf 8389140533) (lf 8389140533)) (node (lf 140752589668512) (lf 76971183071244) (lf 140752589668512) (lf 140752589668512)) (node (lf 1153060609606975724) (lf 1062937480237973536) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3154452519) (lf 1035935129564659776) (lf 3154452519) (lf 3154452519)) (node (lf 12027736546106338197510) (lf 8486529189186280128556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598295080) (lf 98418102403120) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 9482761497348356702400) (lf 8781541988576371720240) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 112161730035853) (lf 3178833) (lf 112161730035853) (lf 112161730035853)) (node (lf 131403519221927) (lf 8486258964412544385052) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553951382) (lf 8412724206189379584058) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372026984762366017710) (lf 9445471633052583362572) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893333) (lf 3441023) (lf 10268893333) (lf 10268893333)) (node (lf 1564851) (lf 9372080982320913285148) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 9298185950421209350228) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089207) (lf 8117360107336654782484) (lf 2089207) (lf 2089207))) (node (node (lf 6510092321) (lf 954870334929666092) (lf 6510092321) (lf 6510092321)) (node (lf 8523358271) (lf 1080989266169593896) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918501) (lf 1153019920293822476) (lf 64328745918501) (lf 64328745918501)) (node (lf 140204578824383) (lf 9445723845626832846880) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57728185999397) (lf 1008922877850550356) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695949) (lf 7896071250339426730030) (lf 1695949) (lf 1695949)) (node (lf 128108474212521) (lf 135804450734148) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211535) (lf 8707908134668730171440) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543675923) (lf 3162463) (lf 1543675923) (lf 1543675923)) (node (lf 4362477613) (lf 9297942725255005323292) (lf 4362477613) (lf 4362477613)) (node (lf 1549304248956272664) (lf 1135017070146060352) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 9445818464107210014896) (lf 1071933684510654476) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119857371906194) (lf 1135014318682636312) (lf 119857371906194) (lf 119857371906194)) (node (lf 8120705081) (lf 6420241649148895789096) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918370892693662) (lf 9298194964217533874272) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8523849851) (lf 1071938082557263892) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008911880453079192) (lf 131954482987054) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 1062977070778040484) (lf 1071955127537877012) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889590849) (lf 1044925280483311652) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12416589993) (lf 1117015865977405536) (lf 12416589993) (lf 12416589993)) (node (lf 5436465223) (lf 1144046258425413678) (lf 5436465223) (lf 5436465223)) (node (lf 15906726115) (lf 122057803939920) (lf 15906726115) (lf 15906726115)) (node (lf 3195173) (lf 999920069864292420) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286727) (lf 3408169) (lf 1044957166320730180) (lf 286727)) (node (lf 3959808045) (lf 1117018065000661092) (lf 3959808045) (lf 3959808045)) (node (lf 7449731143) (lf 8264979113515059462196) (lf 7449731143) (lf 7449731143)) (node (lf 68726792478821) (lf 130853897093200) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 7896017197248293535772) (lf 132503030849709) (lf 132503030849709)) (node (lf 8255152219) (lf 9298122889031309770816) (lf 8255152219) (lf 8255152219)) (node (lf 958563) (lf 8560181039900245147660) (lf 958563) (lf 958563))) (node (node (lf 18143888187405) (lf 783712101566103580) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 8264916056523206393896) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 9372063005305799114848) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114833147) (lf 8781641052375011262484) (lf 17114833147) (lf 17114833147))) (node (node (lf 15235063971) (lf 878307492533633076) (lf 15235063971) (lf 15235063971)) (node (lf 70922862469153) (lf 7084387488397454164012) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029942616163) (lf 98417028661280) (lf 61029942616163) (lf 61029942616163)) (node (lf 14167680482238152835136) (lf 8707755005684329529380) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 1062970465587003472) (lf 2483200005)) (node (lf 892973) (lf 6862945483724127797272) (lf 892973) (lf 892973)) (node (lf 14295916691) (lf 1080980470881746996) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091565) (lf 666609716033650700) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136348821) (lf 3342701) (lf 117110136348821) (lf 117110136348821)) (node (lf 417827) (lf 131954818383900) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 131955624050772) (lf 68725987057749) (lf 68725987057749)) (node (lf 9224480056518695862450) (lf 8707863078881247084556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223348365) (lf 878307491057238046) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362559533) (lf 7822257249148155150376) (lf 4362559533) (lf 4362559533)) (node (lf 8657838113) (lf 806232303625043980) (lf 8657838113) (lf 8657838113)) (node (lf 8389566573) (lf 8117360113933724549152) (lf 8389566573) (lf 8389566573))) (node (node (lf 125906229436579) (lf 1026927929907249210) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 1080980470344876076) (lf 581699) (lf 581699)) (node (lf 9076843046387410583718) (lf 135800692539428) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224686273) (lf 96762392510512) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13423018118) (lf 3211591) (lf 8781695135152958406748) (lf 13423018118)) (node (lf 129754184655012) (lf 7895918118056491204636) (lf 129754184655012) (lf 129754184655012)) (node (lf 1098999269653364884) (lf 1117002671233892410) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13503516619794991923246) (lf 8781370831999322030092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319124) (lf 9371954881531346681884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053717709) (lf 136355549610104) (lf 139103053717709) (lf 139103053717709)) (node (lf 16980549845) (lf 8560009907512451268628) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365609119) (lf 1026927928699289640) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389042221) (lf 131954818482216) (lf 8389042221) (lf 8389042221)) (node (lf 15772475619) (lf 990890333708189708) (lf 15772475619) (lf 15772475619)) (node (lf 2089087) (lf 8707755003485306273824) (lf 2089087) (lf 2089087))) (node (node (lf 11342766215) (lf 116561655914580) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 1117024660526923820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 96765009854512) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326211) (lf 1071953475720052784) (lf 3326211) (lf 3326211)))) (node (node (node (lf 401421) (lf 3211609) (lf 401421) (lf 401421)) (node (lf 130854635831471) (lf 6862963500321660567580) (lf 130854635831471) (lf 130854635831471)) (node (lf 8120885333) (lf 9371954898024021098554) (lf 8120885333) (lf 8120885333)) (node (lf 132507192107241) (lf 8191147079233580695564) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416458905) (lf 878287699444989976) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 7822257243650597011486) (lf 2023615) (lf 2023615)) (node (lf 105784551419033653416149022) (lf 1144046260975550548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8658034793) (lf 990873288056537108) (lf 8658034793) (lf 8658034793))) (node (node (lf 106113677910169) (lf 131954482970668) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 1144046258022760488) (lf 8523341871) (lf 8523341871)) (node (lf 107598678058756990325784612) (lf 98416223354900) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9445881521099733975230) (lf 8781713116566119088160) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10920940896786848227364) (lf 1135023667417153620) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1794255) (lf 8412670156396781273134) (lf 1794255) (lf 1794255)) (node (lf 9150666052579048063144) (lf 135805524607044) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391763) (lf 990900775847247940) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 548899) (lf 3522857) (lf 1071984262045827140) (lf 548899)) (node (lf 1342130966965370924) (lf 1117019164512288870) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 909391) (lf 8265006135112823734324) (lf 909391) (lf 909391)) (node (lf 1639378441399517228) (lf 999920075568562268) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 7822257242551085383708) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967087323) (lf 9371954901322555981888) (lf 14967087323) (lf 14967087323)) (node (lf 2007267) (lf 990868890010124300) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 954870333855924252) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 7084333443002902364200) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 1135039062794535012) (lf 6510338081) (lf 6510338081)) (node (lf 17114816747) (lf 6493992592248802672672) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528357437477) (lf 1008913530995081268) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744801) (lf 9297996777246626889772) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808365639) (lf 135800424103968) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002337) (lf 1062939679261327396) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 581639) (lf 3326269) (lf 1062971565098647632) (lf 581639)) (node (lf 3288702989) (lf 963880281621315608) (lf 3288702989) (lf 3288702989)) (node (lf 8043744303020015894674) (lf 1080987067951611956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 130307497500845) (lf 8707529812508821061644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087519248530) (lf 3285391) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466531) (lf 8412670146501176623132) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861204) (lf 1035945575461994582) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8121131093) (lf 8781695091172493295628) (lf 8121131093) (lf 8121131093))) (node (node (lf 990879889489035404) (lf 131954482855966) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3959857181) (lf 9150422822457658785832) (lf 3959857181) (lf 3959857181)) (node (lf 123710025212065) (lf 1112479277309526028) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224768221) (lf 8781442900588476366880) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125906229502117) (lf 1135014320964337722) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221260487139394) (lf 1080981569856520236) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66527500755045) (lf 1044925280483172388) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303956119745) (lf 1062946276330995760) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1155085) (lf 3342663) (lf 8781713156148537688168) (lf 1155085)) (node (lf 1062946280693858444) (lf 9371657643955939688476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151175) (lf 8486457139288823463994) (lf 5839151175) (lf 5839151175)) (node (lf 140203907735783) (lf 7305649320498383061004) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642887) (lf 3187075) (lf 14429642887) (lf 14429642887)) (node (lf 516135) (lf 1080990364875931676) (lf 516135) (lf 516135)) (node (lf 9298167940976811344028) (lf 1080981572540874836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16443416757) (lf 738671708118220820) (lf 16443416757) (lf 16443416757))) (node (node (lf 1318945) (lf 1135014319756378152) (lf 1318945) (lf 1318945)) (node (lf 11658900736126495326236) (lf 1080980470076440616) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 59930162520133) (lf 1044912086343639052) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711704186634616894) (lf 1062937480238071840) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11745419399) (lf 126457260564582) (lf 11745419399) (lf 11745419399)) (node (lf 15570903238) (lf 9372080991117006307372) (lf 15570903238) (lf 15570903238)) (node (lf 136904835915945) (lf 1044933531652653104) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178765) (lf 8707854091473201627184) (lf 3178765) (lf 3178765)))) (node (node (node (lf 663601) (lf 3490139) (lf 663601) (lf 663601)) (node (lf 26941189365801) (lf 8486276978811053899804) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885273) (lf 1080990366889197626) (lf 8120885273) (lf 8120885273)) (node (lf 132507192074417) (lf 9445525676248111906828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698143901) (lf 878307490654584856) (lf 14698143901) (lf 14698143901)) (node (lf 9076653869361316282518) (lf 9298113863140357341214) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 9298167937122211463254) (lf 123710025162911) (lf 123710025162911)) (node (lf 141303956185273) (lf 1071938082557165588) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863938201) (lf 878300895061114926) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575583) (lf 7822203208151649861676) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681061) (lf 81371847065620) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841401) (lf 792723699739787300) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11879653543) (lf 131955758227542) (lf 11879653543) (lf 11879653543)) (node (lf 1925339) (lf 8412724199592309817390) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 108863664291910) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 1153030364848504900) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 1044943972181082182) (lf 1597575)) (node (lf 3288703013) (lf 138554572824700) (lf 3288703013) (lf 3288703013)) (node (lf 130856783569094) (lf 1008916279774150708) (lf 130856783569094) (lf 130856783569094)) (node (lf 139104396091627) (lf 1153042462899437660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 83418980840616371656237074) (lf 3539303) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864788446912544936) (lf 900825489059872796) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070931) (lf 1117024661869101120) (lf 14967070931) (lf 14967070931)) (node (lf 2023651) (lf 1071933684510752780) (lf 2023651) (lf 2023651))) (node (node (lf 6241361941) (lf 1116999920441557020) (lf 6241361941) (lf 6241361941)) (node (lf 16711622809) (lf 1080959579355201576) (lf 16711622809) (lf 16711622809)) (node (lf 6510321745) (lf 1135043461646352504) (lf 6510321745) (lf 6510321745)) (node (lf 9372081034554964132026) (lf 8117306070738196004896) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88255274378863047984037892) (lf 1116999922052169780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197630113) (lf 9298023798844391161900) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777123) (lf 1062937480237834272) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969537) (lf 8560280132286187012132) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1630343) (lf 3547567) (lf 1071984262045827152) (lf 1630343)) (node (lf 7315234853) (lf 8265096191712208519192) (lf 7315234853) (lf 7315234853)) (node (lf 6241820693) (lf 9298185932829023305780) (lf 6241820693) (lf 6241820693)) (node (lf 8855504637150434525356) (lf 6493974566855176880140) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838675991) (lf 3359091) (lf 5838675991) (lf 5838675991)) (node (lf 3557072917) (lf 9371900838335818137628) (lf 3557072917) (lf 3557072917)) (node (lf 12839492374438441811996) (lf 131956429357152) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389566517) (lf 9445804899425009385484) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375612447) (lf 878297596123529256) (lf 6375612447) (lf 6375612447)) (node (lf 8389091357) (lf 8412580081105698816040) (lf 8389091357) (lf 8389091357)) (node (lf 123709958095008) (lf 135799081828364) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224653533) (lf 990879885126303776) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1026919682631049378) (lf 963877535526600768) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 1062947929356861476) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 9482770506747171569856) (lf 8117459201921619902512) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13691486349) (lf 3260747) (lf 13691486349) (lf 13691486349)) (node (lf 7449485359) (lf 7822176177757792567324) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631495) (lf 9371900854828492554298) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773452463) (lf 8560027917512914272268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214797333) (lf 3359103) (lf 2214797333) (lf 2214797333)) (node (lf 1515687) (lf 1144046257217454108) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 9150593983432754987092) (lf 1826911) (lf 1826911)) (node (lf 974951) (lf 8707601874500905631764) (lf 974951) (lf 974951))) (node (node (lf 4362346525) (lf 878304193461829676) (lf 4362346525) (lf 4362346525)) (node (lf 4362592315) (lf 9298122875837170237480) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971941) (lf 1112518859728715788) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358887615) (lf 8560280130087163756576) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1384489) (lf 139651400097918) (lf 1384489) (lf 1384489)) (node (lf 876611) (lf 8264979110216524578862) (lf 876611) (lf 876611)) (node (lf 132506789388457) (lf 12013142084) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293453) (lf 8707863098672456384560) (lf 3293453) (lf 3293453)))) (node (node (node (lf 5436219425) (lf 3277149) (lf 5436219425) (lf 5436219425)) (node (lf 4362477615) (lf 8412499009715336232988) (lf 4362477615) (lf 4362477615)) (node (lf 8120967193) (lf 9298276008120105762874) (lf 8120967193) (lf 8120967193)) (node (lf 141303419347121) (lf 999876089398984716) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14698143891) (lf 1008913529116033048) (lf 14698143891) (lf 14698143891)) (node (lf 8120639541) (lf 9371954882630858309662) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 9150612004428334268512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1121531563521933496) (lf 999880487445594132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1008894837821505688) (lf 1008913530592428078) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325179) (lf 9150368781461153497132) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 1044933529773604884) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808577) (lf 8707655926492527198244) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 128104984289445) (lf 1026943873429831776) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480269) (lf 9150611976940543574062) (lf 15906480269) (lf 15906480269)) (node (lf 909419) (lf 120958292295760) (lf 909419) (lf 909419)) (node (lf 3359007) (lf 129749620490308) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 106663500726406) (lf 3309873) (lf 8781650087062056714310) (lf 106663500726406)) (node (lf 368677) (lf 1144050657881211000) (lf 368677) (lf 368677)) (node (lf 6107619411) (lf 1135017069340753972) (lf 6107619411) (lf 6107619411)) (node (lf 139104396091621) (lf 6051198665889813790732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516071190675) (lf 3195245) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564880040) (lf 9371810766343270563868) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 2056411) (lf 963886881912307796) (lf 2056411) (lf 2056411)) (node (lf 2056403) (lf 8707854071681992327180) (lf 2056403) (lf 2056403))) (node (node (lf 14832378013) (lf 878296495940796446) (lf 14832378013) (lf 14832378013)) (node (lf 1007675) (lf 8264952085320225423400) (lf 1007675) (lf 1007675)) (node (lf 53332555735073) (lf 806225706555179020) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889492573) (lf 9445471644047699640352) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 99517145063587) (lf 109964250529850) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231053472) (lf 131954818514988) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407143526599) (lf 806241101328810020) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751857) (lf 8560289139485441769508) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13490135175) (lf 3260741) (lf 1153052355081388112) (lf 13490135175)) (node (lf 130304007577765) (lf 9150593950447406153752) (lf 130304007577765) (lf 130304007577765)) (node (lf 134705007206549) (lf 8265006138411358617658) (lf 134705007206549) (lf 134705007206549)) (node (lf 1957999) (lf 8117288045344570212364) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3506547) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025317) (lf 8412724189696705167388) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103322218709) (lf 131956697792612) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114405) (lf 7305631310497920057364) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805829783) (lf 109964250382376) (lf 10805829783) (lf 10805829783)) (node (lf 4362444829) (lf 9298023796645367906344) (lf 4362444829) (lf 4362444829)) (node (lf 140752589652128) (lf 98415686582284) (lf 140752589652128) (lf 140752589652128)) (node (lf 1153060609606975708) (lf 1071944679626932256) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6912548903) (lf 131954483134528) (lf 6912548903) (lf 6912548903)) (node (lf 127007486189767) (lf 1080989266438029356) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404901) (lf 135801497747504) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162371) (lf 990888681219424304) (lf 3162371) (lf 3162371)))) (node (node (node (lf 385055) (lf 3211601) (lf 385055) (lf 385055)) (node (lf 131404458762415) (lf 1080956280014962716) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108003719927611542) (lf 8486511182484352008250) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8855513644349823500462) (lf 792710504794947596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805780631) (lf 3506559) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 9297915704756752678942) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 9150621005030519259220) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023655) (lf 8707655917696434176020) (lf 2023655) (lf 2023655))) (node (node (lf 87046201075363972919820312) (lf 963877534184423468) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228341807) (lf 1080990365681238056) (lf 4228341807) (lf 4228341807)) (node (lf 59930162274341) (lf 1153057303689166860) (lf 59930162274341) (lf 59930162274341)) (node (lf 140204578693311) (lf 8560289137286418513952) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 89464347826477860678582308) (lf 1026937276360065108) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1679555) (lf 1080969475362652206) (lf 1679555) (lf 1679555)) (node (lf 136905372803273) (lf 122057803939908) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244303) (lf 8781695110963702595632) (lf 3244303) (lf 3244303)))) (node (node (node (lf 5570207763) (lf 3277151) (lf 5570207763) (lf 5570207763)) (node (lf 4362477609) (lf 6862999529118679597084) (lf 4362477609) (lf 4362477609)) (node (lf 1549304248956256280) (lf 8412670166292385923136) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1085498367919587504) (lf 1152998479011282956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 119859250970780) (lf 1144021517937393688) (lf 119859250970780) (lf 119859250970780)) (node (lf 3825541145) (lf 6641602578033813061672) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 1117024664016584800) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8389615707) (lf 1153002877057892372) (lf 8389615707) (lf 8389615707))) (node (node (lf 1008911880453062808) (lf 1116999921649516590) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1581121) (lf 900818893063749676) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004452) (lf 806234503990509600) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889394241) (lf 1062939679261229092) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 128105521225897) (lf 1135030264486920288) (lf 128105521225897) (lf 128105521225897)) (node (lf 6376005711) (lf 9372062977818008420398) (lf 6376005711) (lf 6376005711)) (node (lf 16846266603) (lf 127555362160720) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 1044956066809086020) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p39186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108c35351cd861e01128c3d1870c1d22e645c8688a397048404280aea39300540d951c7802a06c28e2c109216e3bda8e1c70d020147060388e96a31710248c551bf8a3612c28dec87310bd227e44f88d110bd1fa646887e8a3770b941cc51b98da21a9a8d8c1c504c544c637091308fd7230c3f551ad919e20e28c5d18b235a100c8d891b787ea049402b514b891e452a8dad1b307e144be370912ea367180c30086a6a36340643949012a35f047c268519ba2ca0bbc37787bca037407c80d840b2029407e20083ff203d462e8d684032336462c1ea90190c1e0184206889d202a233c408849b07aa083c18d8143023a03fa8d6c4032357019c740516b8a6245aa8d4c76109f5469e07381f9009946963aa8660a3471af43a151a18e1a0c8a8cfc3ad0d4d466e035919aa31f04748c7519d96620c94591519b88063d0a8ccc30f0731465e28384b2a32b0c341cd5193a13e22728c8c0e505dd463e02b83e101f946360708046a31708c480c47d990621f623fcc8af0ff121ce4688872a313075c02251879146461684b84b2a307123c27d5181891e1d5429684faa2ff1b1c39e517d810a433a8bdc49b01f945e61fa812b00ad45de118860ea2eb1b8436e84fea2e71b8436e84f49f4715542ac8fa2a2e30b7c35185a48b7316e41d9516f856606d28b6c6710cc145ae3aa84faa2d3183c8b3c4fd10f145961c7839505dd458e1ef916185620abc00f506ba0d6183a8afc5170a4a3d528aec5171d35207e440881ea2b7456c8ae850b0a2e410a8aed15b2056140c819515b8a1a148c28c9022a2b3080c072804aa2af0124023831301d145560df9052914b0084029906b0c1913f644088a489f313f41f384f8a2a7032422e50ed8dba0ddc87647678dba1d9a8a8c70d0e790b1615682c7058a068c042801ea29f0aac0508309058d45362ac9090a29714bc268485b90b60f6a8a4c83b10bd1bd636d86f4a15f1b6c857514786e20e6a8a2c6db0bbe42d237cc6db0df1450e1868044a283234444f50898db6422289fc317211144e62f09138a27b0dc43cd83a091af236446b513b80ca01b473151398db60c54379513782e20e7a89ac7dd1077234441d5133a25639ba857c5e5215d44c6066912f8846117a896c7d91062210a895c0691f9144a61bc8260a24f3b6c0348e20a24b01a479a51239cf201a47fa51218b96447e0e485a6a2370db488d511d8ad61a9a874c6db062a43a288dc1c50512098288cc6db0bb61bca88bc6db21d14456362861f0e75444e36d83150d7a178437951118d3e1cfa887c37b0cbd43de36290f6a21b0c341b88295073541e605284cc904b0b4483c88048f971f2c412510b8dba1c1c3b1510985560c1436482c6916b43fc0f2480b916a202a883c1b5048944163138740a20720cc463c8c9118d0b2e15582caa2031c1c39e50ff901622d446550fd85560c1416350fb8c4e092a87cc623036943de30f873ca1eb1b2439f50f38d921fd241ac7cb10691fce46487f2912b22d444a50f18db61afc87782d70de522de36d86c306161bca3e6c7cd116e1a22877c5430b4d43b63898766904f1f3441382d0a1d720cc404c8c91011223e46c888ea1d31af437950e78d420bba872c7070d4d438e12e82ee8feb1c1c39f47c98f921fd2870c2ad0dba1c4c35350df85560b12164c2ab0591437611082231cd5436e7bb82291c95436644788d91009435e11485f10c1d099e383876484cb09941718266a1ab04a40bf50d3830a0752868c83f0fdb22bc3f650cf892a03f2866c141027e04043a2c2ad06461a5417742c385560b0a3a0c7450d1a1d0252aca55163a0cbc59250cb8dc20314211845ca14b1b6c35f8a3a966b1b1c3a14b33967a2ccc2388b348b071b6c852457d8dbe07342a485a4874715f43478582873f0e8c16a839ea1931cdc3de84cb062a1b0437b50c7992e345c3b98d18a18b021407e50c38d9615e2860c79d06e21d9a85fc12700ad226e1c9838d05dd16e642085b90f8b1f1444d50bd84860fdc02c50bb914220f6461883ca1730b8c1cd50b787ea04b402b50b586221be2859c83b11a2219a1e3c3a9078d42c636d90af862a1be2224c5551a19110e2218691089142b6346869f088142ae11e8058947f0ac40639060947b07242d44a3b862a1bda51cca3b147228f42328a3ea153029422250a7862e1be2852c3170ded28ee51a8a3b08ce28da51ac46b08e228d2851c6bf0de1428606684f306fa117434f8766a13f233c408509d8aaa183284dc305073942663ea9097915e21da84ac3a50abe00ac1d948198f8a2062849c0e10151424601583a507660664847c84110032204400481391a2204a836d06d1025423624d83f0a11717dc12a820ca1131af437a50878056076c2ac8196a10b00541008048a1070c4c1025081861e0e8283fc8d5117121164678844a0fb0054024507b8be21832410c2d1104241e646c8826a0ef0db4135507583ea0122839c811119e1f3a838c1fb009141961be870720c91f6e46787daa0df037c177506d91a21f72835c8a511021f5a834c7d30fff230c3ff50678aae1832442c8871109419636e84f10f1e1d9a831c4150cc5418636f81c905dd417e0d0801ea0bb0c3c0b680e8a0b71b7432b8d1583a216aa5b1cd150b622d8a82cc1c90b49415e062845ca0ab00e41e550538a82164a828c19d003d) (ReplayFast.packedGroup 6 0x17dc10651fb880e47ea966c5ed07e14b2e1bb871306454b2607291f6a58f00540da52c5904e20140f252c38cc216fc33252b387524aca95fc439257d407e091901ea58300ec17752bf81ae025295ec5ef0c194aee03d8102a5730fcc39c843f09a54ade2fd908c91b3104c46c52b587ee090c02e52b38bf64822958c3f70482016a957c59d07914ab61108052a5131b0c94452ab80924aa600a9296a54f02a436780aaa54b14cc26852a3889616141e552a1a25a0eca94fc5ff253b17f4353529b815202ac36790dea5331b341655297836206cc2bb82c6a52b19dc39b8638a527006403d81b105660262948c84910e94a3e22883baa51b0884910c5f703064882945d0310d4e17fc1f85261880e4982944c30b0de94a1e00c81b2a50b1cc43535283893a1a9a940c3f30c6649fe39c91df8e6240c48ef86a6a4fb0dcc443526b8bf608fc9354007800e0ef293dc8d3008949e62ac83b2a4ef10ec1d850c9847e432293ac3770e261daa88ec571223949ce2a185a4a4e31e2c39f526f87ba0fa431b526d8bf649ae3358636a4d319d42bf52678bf6199c31b50c98cd607d414d91f90542097483790c8a4cb120c258506f81ce41ba068c45901a148fe241923ea4c31564930525fa4be0eca931c845107149861d9858924bf20e442283bca4bb1b9c66b525b8cea15cc31b525989ce495e43f884aa4ab1b1c39f5253847a0152928c037249f07ec022522f805248ba926c75509e9031e06380cb003d492e0a081010646221c34f868d24931114269524780c641b4106524582560fd402d52438026011a920c183041948fe28184b0a11b1054846523d806e007a91dc71f0c1d48e618490dea46f05f40698094a46b1f9c44e485b90b60832919c871096148c68fb8044a45f183485d921290b7206c42d522d90622372915c3ef0cb548a612682a08adb061c2b65227872e05f2912c11b2189488e100829ea443096c106521f886a0ec290ec185003d486e1cb8671053d486608a802100a5485e08d901ea42b168486948c989362322909c43b076948463aa87b8a41f037c46951fb8b120ef28d4c3bd0c8e4686458884ca30307d4150517183ea01128b5c31b042145561c591faa2a703840225135a26a018a829c8d320a543268fd8044a153036c07182eea0a70bbc12e829e8b2f104c1e2456d8ada165c2a5501f810a02aa80dc59b03a928d62f788e584ae1922471c215054123662cc83c691ab001c03148d383de07f417748d183ee0a82467c3f3219116e61d285b8919310548b548c3882a46a2460c6d722a922fe10b90dc917b1b3c85448bb88ee28d245cc6d720a5165636b85948b271b5c2c943b1874a0ec21dac3a507690ebe1d283ae87670e941d946eb8da61baa3a7c6d50e9d1d2e36a874a8e9b1b543a643b9874e0ee21dec3a7077922be2d78cc685770a8c15d43bb874e0eea443c2ad2341215680d83fd203d20de20a9180901f20dc407483191922152008c831002120be418882e903720c440d48039062200a3f7c8310fdd20a646888288ffb23443fe448d910e1232454c8d51171214646a885081032354040488b91aa234a440c8d511151fde46c87f690fb2204472482d910220b2437c8af11c521ae457886a817b230c05e47c191861f02434c8c310d1212646188488fcf233c3f347bf919e1efa436c8cf11512166467887c8d1323043444857917e1a2242ac8bb0d11214e45e8688891b21bc246485190da12321edc85707b520ae42a83da9053214c1ed47f190b20f6a3f3c85107b50b4641582d08f8f20a416840bd8fe202f2040c7e7010100463e380108f871f0c00847c18f8200423dfc7bf002144fe36d913ea28b1eb48a2511f8dbe447a890c6df22414466215915284cf1b7413350f1862a44622e0c5c121e143be36f90eea21b1e6c88650c18dba4302850c6dd2141428e36d90a2a16b1b6c85a4a3b8db628ea51ec6df14790f2e1d483caa0ab0ea482a47638dba1d8a3b5c6dd0ed51d9636e8764885f0eac21746f78db61bda379c6db0de51bc636d86f08ed31b743b442c785560b1a2d3c6df0b4d345636f8d148b571b7c2d545a38dbe168a82cc6df20b1169636f85a48b531b7c2d443c987520f221e2c3a90789152e1d6854a83130abc0c450578dc2415a22dc6e108b5118e370846288bb1b8422e44618dc2118234dc69b22e1444e3cf9112a14b176c852487f915e21fa906c2ef01c6482e15e80a8a413104c1f85031892640c2903c1fd03de48160a0813f05dd480e07381fd0089480622883db0776214c4688846a3ff0f741f384cc9163220445851fd8e9219228f8c0e123e147ee1c891f7806647da8fcc38b04be0a7a8fbc03505dd47c68f880aaa3eb17bc32451f38b1216da8f8c013008947be1d991eda17618328f5c201009947a639484b2a0ff0b44344907f1051479e18380a8a0631244353501ba03610142039030a3cb0c3c18280aca3c7080c17751a38f72468c3dd51e18dda1ef23e8c8d10fa1477e1d583f087a726e44e2877513810f4601483d307a210ec25a83b110ef21dc457883ea3bb1c443b351ad8e52183a408d1ad1021476e39087292085461e1ea83d30e52461a853c6db214d47660818323855a0c8a8ebc6a723660eb41f8445f8dc2117a449c8c9112547560bd8177061e0e6a8e9c119204d474618d820ea39f)) (q (ReplayFast.packedGroup 6 0x499e2b983f70486499a9f0c1110a12120c8f453df913e18329eec02507614e6e225939aa7b70ec443b84aea7b30db413153d78ae618d29eac87527a720f41d752af80764aba960c03925814f4615b8c10a79f101c1dd53cd803202b29e5c371278d48261d49208a793150483f53c7861e0e729e2c0c508bd4f0e0c7819106a54f0608080fd277f0dd419153bd815a4eee00c81b4a73b4b1c022531da63a01129c5c40927154d8e25f86c70e754c9e278837d0ed12e1e22f932708b929a622e88ba94cf0cfc1a28333180129965338b7d14ca0c945344b7d94ce0ca41978b7c96f708fc9b14a6794ce2dec19d8b86a3c34e747304b8f8e6a47825c2d3bb172e2e141928b8ea7774eec5c3833116f94eee195833d16f5030e06180bf003d4ee6033806f1a854ec69d793b0a76f157c2ab8e788337076c15b819aa76b15541d953b38cd24d8a9d8cdc500d234c29d7c06700de34fa9d6c06f1ce54eae1d9908f03354ea62b59030a74f032400f4e5780de399a65cc06f1c4d32ce6598e6b00de3a52659c06700d23f12656c22f046a3dda519ce570abe3ab2518c06f1cd128be5178cad146211ac5194cad88de11b465c4a2f995a28bc23b8cb2a74b00bc2048062a0ab167c82a4c4986920cbc62453a387fe142c20c53a180520ec297fc3ef07c219a43194ced8d624bfa668c5b3159d333636f86dd0cb528e62aa85571b4122ee51c88bb199a11b42348cd6999b33442398cec917711d445d846f19994e7e5a38cbf0b6a331a9cec4511ccd45b63aa916ca73704c427b539989060ffc41444d5805e0ef2267c4cf07c213529cbc0cb0182011a429c8531e3601b47c65395a12e12da9c9c10126a603f2429c8531f1941ae8358052a723051c0a288d2a71f047c867538d88a24e2e01783baa713126c0a184f690a7214c0348e56a70f425c7cb4fa18e5212d2429c8531f424e161fb8db09f2f10dc91f4db1823a015a43dc8770969214e8bc8f97023a36c402b872910a520be417887aa70312c49bed09710c610627cfc7cf00a5038e071839102fd3dd61d88ed590ee12c26d8d37d1e363b549c08e571f1a36c47ba4db588324c3c42f4db1820a03846da8db126fe05d47cf8141270704fc93d538180d23e329bfc0e107160e4494d91f7010649ea9bed37d1cae01cc7c6537d9daa42dc0888f969dab3b549be81091e354df676a937d022e3e5a9bed37d22f2395a9bec1131da94dee1fb8056a497492c07e4f9f806e02146da8db102423e340368f1b01c202a48c7814123ee0c1c7bec3cf009936ce2f882109b5f45241d8470b85f21c2a429c0551f1a100c7be83a507ea3e5c1fb83a31f4236cc6d782150a2e4dec13685f100da3c6c7cf8741159a2b54307855b0a9e0a44149889d14c62a743f382f903ce121c242880b10a53e7e7cb8f7d072e3e7c0bf80e1088610d45564f9f874a14c47cf843509064d029bdcf751f194de69bc84b29eeb01bc7ba5379a62e21c297ac3f725e94dde0df85b103c54dd60d881b30ba622da9b9c7690ec60b5451dc68d0de918f62f28a3a8c6b18d41f1863ca18313b48605371893603fa875c01f22c2072c177470b83ca43ac1c447098e121c2c1f8436786ce1d329b7c5af11714db612a820e8fe3120c3f848d9879a00dc46c536b87ea04ac26653698f761ee435e8a3aa6cf05c41ce53658dfa1d32662c78d06f6194c1334cbd8d1a1a44276845d05ca1d9a5a4c68b0d3211125a2c6c9229d2d0e65e8b49168a16bc5a14cbd998a16d42d98cbc998b33142d88cc0a6c717ec31c53618e0e1d9a8cbc483232d4d7e247841507e14d762828418a0c71d54831535b8a3a1062932c50524c94d6608e9342a6af049402d53558fce227430748239016208a97bd2f721894d4e1ba8886a6a30fbc31b534f823e1254266534d8a5a49329a5c12d00b94d2624d934782424312958c12b25614d1624a8100a687050c0bb524d882a49329a0c3db212e12ba99fc11b0286431299ec6db0bcd4a7631e86370e124a7299dc1f7047e0a8299cc2210306014c3e087d2a66f047c9985335a47e120c97853338e6e14cc26883ef0c654cc60a1817aa2df04c441b4099a2de0262997c3970541200e40188a6810302043e3532d910e040a0cbc183032d4cae20c9329909221828dac3a923694c9e20883c6a3df0e948f7532589360532991c5fb0cc14c463669310a643020c1775301886a4c0297ec02b25f94c7e8478196a5cb087497251bfa37e21dc1d8531d802602b298dc5f1043a48d430653198056157c1da53178be21f9a98ad0ad06454c4e0908056a62306bc86f530f8be220a2986c5fb0cd21d5432d51b5882646d2985c5f1043a0832984c253260f17c4106530583f606d2980d30107614c0e21d9277260321dc96c52ff85ee1baa97ed279211e421a8f7c55523dd4b7e01492dea5f7134426686c70e121a9a97cc71306ee1d9297bc375020149de0149276a5eb090402c52f384b6491a978d09707b54bbe23283baa37f10d48df52ed907a0ec2975c0e521bd4ba60668460a1670ec48598478a3c707c48f152e78cee18e2972c5f121394b8e20587e6a5c30c2416352df88724afc86883b0a5434a8402947ef8fde21ea96ec43d253d4b6e215845ea5b3142493252d782464b560428100a5a70fc4080871506454b460438457085d069e0d3801ea59f) (q (ReplayFast.packedGroup 6 0x7e40f582ee806301f401880d508aa02f2aa2c21523d9550e06082eeaa8321148fd553fa12a210440c953d8be2088c920530b8aaa17c410e930b000a47b28d9d1b30cc941ee84a855f20f62102a9dc5ef23d954e6a5e9537a2924e8a985d2e523264c2aa9ac431075d54ce42f9531907652f2a97c5f1044e4272a96c019036154ae0c08db2a0f713f483d5529846246b283dc21d20f5549e0829370aa4b17c40cb9523900618429aac5ef26a94f8643893e0a46751b42418509021610ec91955218112040aa8fc49509a554762cd90d2aa3713f43085169a7c21ca48b452d982164b62a8cc085024202aa96cc43b25b1545e24a80fea9a7126ca6955158abe08b430652d7892a4b5aa89c4391d9d544621c8efcaa1f04340898ec0aa1b06e488482a0aa1707cc15e81b8aa13043408c8f48aa0f4264029550587c20fbc31c55038232044c7614ed59daa49daa80c40129ff148c20c54fd822610e4a7dc053225a0ec20ffc39103fe0a826b9c435087235caa7cd277225a48627b1c5050a3a3d8aa7bc55929eb060c98f54f39eae045476354f18dbe0f2aa77c3cf00914b3e0c192cea5170fcc94554b787ba52daa76c401083153ae1108ecea5c7120c2fb92e2a9d319d49eb54e785620ab408054e58a2614a482154e38232014aa70c1f900894a0e24f9282a9bf0f84a6ec3ef0c75536e0a0946124195366373847ea9af00740d854d58a6a05eaa69c085020553461ee83e90c75533e1b58886a99b1b3486f54cb8d1a1a742bf54c98dc20334177533d8dbe4cf2a63c52310ca1062a62c5110831530e436885ca3fb102c8fe54c18d8a15faa5fc6db117552f621c93a0a7ff0304074531f80564c7a9f3c11b27fd4ce611d93e68337009c0cd4b7d80464ce2533ca6716f94cce1f993328fe30ffc3f854ab88024d6a930c02b24c14afe01492bea87f08fca5547598a621d629c6c40927194cee33a933aa6cf0c149b340d1805649e201cc03901a1496e11f925aa42700a4909466386de198aa1ac35d287d135620484d486c70d8ca1a53e38b624f8a82ac41320a923260a188c8918316c446051eda3da0eca9a5c3f5269552ee3d0913ea9730314897456d8c0215b288cc6e1223143c635f90f0a96f0fa431c54b58bee0842a59d149076552c601b94b0a9570fcc10086750ae606e493581b3030a061c31a873729660054a5554b3879a16ac94485e6a95752ac02554b1879a0122a57c0c1029946be24a91aea95b05a49c754aba27e17aaa54c6910de9529e24e8440a94b088442d54a38862485a0bcc11b0282518c1b58178a9431b342bc549fa31a038408d920f22aa402290bc0e1242d443e887865aa93b05041c5817a8a87150c2e29058a937123c29784cca93300941d9517d824645f2a4bd14908314c0e0859302a41f525c023920f0091525e01a803320de234c02654959c1a524e0348d5ea923143c228840509cd523e098825100c552360709170a91710e498c54898ae606caa43c3170de952162c485b8a90710441f854818ffe2052a3fc435247d51f61f984cca8f7027c00f547989760fc2a3bc44b08f951d624184b2a8e70fc48cfc3ab233d51c6121863aa8df1b04378546d874e120c20287e6a8d7197c32e837d0c0651a62788766a67f126c99f531fa63e0ecaa33c0ff28cb040c042812e8cc7059c9e3465d8cc60fa432e405d87ee0172a31c08501f551861d4803b24394a3e202928ea8bf1b3c05292e0a8bb1ab42da945b86021baaa2cc37904d5515e31f874ca8670d8ca19463d8d8218f23e1c8010f8551562f090b0a8a70c14a28c6c921bd513e3d1831121115136262853ea89739140368e94a8930284074544784463912a22c1f50365510e2628740a8830dec3b4543f8ee650f637e874ea877092c0db543986e61982a1bc6bd0fe9234633c88d0a7234e440225069a0d20662a1ac7050e9d2dee3358b7aa8671c1426f874ea85b1b0ca16543186de0e72a17c30b058d50b618586f6a8570c2c36190dea8531b3c05390fca84f05bc26554258452014aa11c1832121508636482c6a83f0ea41d593c4a83b0c443cb9146a72f01249cb91e2a8371b042c147598eb2051c27d5419a14e42c40265417a15e505685380448f0b0e0c39187849bcf3fdc6f3806f1f5d504e02385e30089422e0c1908aa8231a9c8d983ad26bd503e1f68664a6db17dc9b6540786120b0a6f3cff7280e39ec0368f3d023a379aa06c02f23f5502e28b84189bcf45e46f354098baa0e8aa03c0691fed50161f6801ea8070dd41774de79bce4002a00c2251cf54ffe0429225093a433c953844101554ff645886489167191c40dc81b11654fee01b83c6a7f3150c2d153f799ae05bc5594fed90324a32776c11d00a9379e250805700aa494c1f08f7f27f24fdc77682b71bce039c1618443086e2a126f3cf7f1dda0adc9fc8de51bce4fcc7f688d3051e40260a081749fdb4fcc0228013006e040407e8fed06ea050c19190090d3e1a3423182cb08a22a1a9fbc4a11bca379c070937f02ea038404293f6a7f3128408b8eed01c2021491293f7820202ac9fac14126294fce044813f01f94fc618382c2a7df07ac0c281b0a7db020c06e80aca7d715dc2b786a6a7d31b8c45b85bb0b6e075c2a681b8a6a30f849a853e78e5217bc83553e5880249dc8a4935aa7c706fc2cac5410b29) (ReplayFast.packedGroup 6 0x58960fb91f9241e039c01f906f21c654722fccef11bde17e2b11cdfd0bf23bdaafdc1f723f240760fb94b1004a57ec41c8843108a1f6402980690226407477f938d267e40caafdc1f7004a0ecca5e854d267a01a47058eff0bf30384afd85f88633009403495ff004a404c0178319076220e442188450fb24a3c029902302264cfc77a5621804a57fc034902aac3f03848f555658abe559484a561d8e42044c835561ba3f2047c24a84cf23fe13340bb817f2a1a0f8c0a1828526c21982b0cc2bd2581585609480a901564a6c16a830502fe14bc25c84bd082e4b4ab08c0e1040201140098129253609340ff560b87fa1062b04c0e1025202a415e8495219a45f2afcc7212b31536e24a93f302521254912808529b557b641e88612a0153f6a80885f22821c84abc4f8d8db61b743dd42bfa2c241ba030c0610ce20afc1148f8ca837584c0264f8d804a57cc0349037004a01a41cb9339204a14cc86a94fd1df1334e2aa953a80c30afcaf682290c0a0e8c01283a500d23e341d98cd30a6214cca0d8841103217c4b058061081a54f47c5541b804a0ecc41c88451f12408c9c69013006e582401283b31082200407095f90089334e0128f8d0766210c3ec8053020a18141d183972c2205fc0bd80e12836110cb0a94f9086a050c66985031ded506e0128f8d0766210c3ec8053020a1814027941b0e6a160c08987bb1ada35c41be88d32451585601283b310861f64029810502fe0384b04cef5088610e466d55ed857e0e5c01281f523020a7c10a825100d258541cb9181042a00947008dff0be25824812853321aa047cb0b8ef902fe1534af6941aac13460410a94f92c12528c77c561783ea435408f817f293a039c83795a92ae158562aa83b31082210c40c87d900a617c410783372b31584e01b83ceabdb1c6430895ed114d5846b08817ea42b097490a54e3804a538c1d9541ba836133a871d1f921c55846060817aa837506c3de560f8c0a0932b06c7190e8e1ee215fc2bf072e19e41008605009e48a2b05c8411072210c27e87e70fb218442528052a44f3fb442048e3a506040a15fc1f70cf20e5c47182be8fbf0f7427b42bf857e0e5c33c922304a207dca58853321aa2e3c0348397004a489c0298105022605ec778813102864e9477b87df10924e32913c0250fae1f3c3e988190fb620f498383b107660604ac7854d036a4e949708131244d37ee44392cb0f7119662c284d4857f07dc33c839711c607dc33c83972446094415f94b12c06195e03480252052404c2f783190762210441c884310321f6c42287d9041e4e949c68053063604c4a939022863310c421c92171de90afe1cb86792302488c027860507f207dc8fc825d00d2580c6fb8dfb20de011491880170dde0c6415f81af0cae179c3da86590e121d0ab04c0252c015556aaa81b4ac0f17c4acc50d581c24352b02d06f24614ce608c9338ac070094aff56018762538e42187d929c557fe08c95fd80a61f4c41e921eabf70af491855f983ae065aafbc02509961344218810529f557d621a8ec2aa3f048ca8f45f9804a0ecc9ee854d0bf157ce2f891eeabe33b6caf7c02529f957b63ec95eb8226014a04cc00b03020262af4c0251d8252f4af3c8430fb2543c02954758a1251d2af2c31b25ad578e2979182abc317bc84e55dfa9f23b6a3dbc7470f6d577608f95169f4310ec2418fa0abb704a426755d9875a061c00f55d7855602b27c6c55f0aaa3e32aeacda51b4e478aae9c495020557463628580ab9f0c1417755cd8ab24c7aae5c185030e16aaae4c52f091e230aae3d2cb09f557162f79277217654a232bc6530cae179aae1c5f123d956de84a855f046e56daae0c44b09fd36d62828483074a36d2adfc89f083156f683791e3008955ce0939572ab770f3c8c655b99f9a3edc2c48fd0ab6f1ca4ab255b5835202c2ad9c2550bee060c42d54f58ab2085ca7a55b1a3c641bc0264829905222aa303c4350a2e0e949d1885f0c0e4e629aec3ff26b956be3c88266ab5b145cad5d49724ed56a6a2f82c70d92133aad3c9ef13c6119c50a55a5a2320f2aad1c0e729c156860e28204ab3f14141ff9496ab3b227c309559b86da0e6aaccc3b32b2f42ec30855958e5212baac9c431076156461c18f52ab1f10e4778558d8bde101c3f3558b8f620e7a9aac2310e524d52ac4c3710ed155a62f7956890af048402a448d891a215aac3c005296955a62af9568ab0b094432e54118e5e1cd4a08558388a255baac0d2770876042c9cad395107d55fe2d083caaafb0c74105557b830e152a9ded0bb22ef17c48bb45f988624ef218fc20b041a0c7c2fc88a8aaf317bc307460787b220ec43983af0c0e12ba96ac12125a922464548891118155de3a187b4aaeb0ea41e75573848e0152905c0e5241555c60c281b4aadf035c859556d8aaa00a41d992e5908213f4972556b8bde55a611b91ecaacf0f7caa35565908213f430955638abe4c7aab0c36f07313c6e2af85551e35557ea4b9094aabb1d5429687baaab7157ca9d5559913a555e002909f260d55560c09306aaa7022400f555187ba551aaa7d0ff0dd5553615582af03693ee61fe83ff1f71552e2aa8a04aa9306a49f850b3805210e4859502188020ff48105547848e016222ac3df00b1035615582af0d261a8c2bc81b4817b037404180aa80fb)))) (q (q (ReplayFast.packedGroup 6 0x38046ff9039206e04a4b09937f03fa0a4486a81750df214bc993902d0e9228ac5e68b990efa11d45e784bf1755489691c80aa87f708941fd922500d20194b018f48a44b080407080450026485c08d9225254e529a912d217023648949fa810087f70804ac78225004a59bc2a6856b0ae20ecc41c88430fb621143ec805300d2019408294b107f63d0c8be8131274a590412d8f5087f750fc100867501c217e4022843d0026005c01680a925360aac16d83912516488c0ba83fb291d59beac786752cb559b633a86350c6e49b4150829b0bfa513c68a85e6acd70b5413556698d7a1cfab33c08502360402866d0cd01f95996a5183b0acc704a4b0981f503fa021494d42eb85d609aab30c0252a0f0464a838723232d596e1f992d722fa0dd4b2d565f82920bbab2ec0fd02020504b2dc323110e17fc319565787de134aac7d0852cae01a481a537f81c2563c9bf565784024214012965f2cba0194b2b83b1107201a442294b11c0638147a7901901c25234094938d22aa596ab2fc201210a0094b2f83b1107201a4032884529623d3c80c938d267e40bab2fd085086a01a4813565d8402421401280652cae0ec441c8069108a52c47018e051e9e40640708129271a4dfcb2dc17f0a5e40bab2bc201086217e48429656acb31c8c25b565780d23d3ab21cccd2c8559560429653823602a2b28d26d0c6a09ac84481d10bcd593e1e683c4ac27038402696130089593606e9230ac97088478e564984a20a6a34cc699088154ae33a926ea10b0194114908500c200940348f4d1b1a363c2aa83b31082210c40c87d900a60414a879509010a45f496b831b06ea54ac0fe88d301ba07d494d552b9b1e363496483cf075200dca95801ea5930124964804cac8f58ec14d82a106da226c9e3508580d201940309085047657a2ac2c5852b0942160329084ac8b4a2437a86bf0369590e1779639053e579e1b88660a10b08a403496432bce018401285f12c063d24842854d23d942160308d8f1b1a0804337964501ba0394b23963920ea42142f5829f006a06d444d9288ac8b01846c78d8d008a005401981b5057a48c4b1c9645053d591e0308d8f1b1a19bc10080dd01ca00fcb1c951d053e0bbcb22c36f22f9590e03480611ea2018411480690bde590cb018f4904b645f496b813106364e94836820eac870184af380692c123d0ab1fc201296158f6af78eceabcf0194034822900c20094af3963f00d208a403080252c7a425441c88430fb621143ec80532c83041446c866f2a123d0c0428495020203f4204802f09aa04c4031858504a24b2c32e563f80ca58faaf3d63d2bce4252b1fc06904520184b1e90950abe210427e92bd1ea158f603480611e2958e612e9638abaf0ac4aeb45e98dbe1b6c2f4563b85560abc0d8563984be0bbaae0c1312b8158de080963581161a9ab19d0890dea1b04269551fa2fa4b5c9a9951eab9f0aacae747c7863a1f1ab18c8450f9d58be46b874eac5b1e84944562b83ea53bab14c297072e19eab13c3970cf2488aabbc68b0d2a1b74abb56259ade47b27cfd2e302323e7ab11c811259d195e08d8656ac43157cacc5533aa665402896d219225a484ab0dc40d0fcd585e38f9578ac2b22dc0da5611907e1fb404e52e18d9a4b821edc3db212e12d2b04c1f729610c6601b83c880c3009411495f30452018418c95fbabde01a477c55c384a24e92977d2c108b20f2a86bc0d301390186977831900c208a401295f32b861c8408d802503ea47c421883b1108213f486b55c380d240e2ac7d15522e154462f7860aa687046478152ef863200941148d6f2b854b3601b8044a03b120c2574d6f8abe155442947d183fa4a6a18cc229063110ce08981191e110c662198061004a0c643e880691f26556c81f486f9082206491047d18cde0c6421980610c0a013c3e896112c411f4603495ef1dfd0c6618c80690866080401287210fa20384a5880450026005cb0a886f2aca4ce47c44d6baaca3b3a18cc66f0866181402788d91ad6584418c4d6b80d21f4639080252bde3b3c2af96068caf0214906443380d207dc03084332c42383470595ef1dfe04a40708045002600d4019915520124832219c4330fa207dca58802500d219bc437933904b6195a437d60320511f460fb94b1004a10cc337872110de04a407091f123d6011421885d5002e47241d882931082435427e852f097212f43078417259910ce0fb806129620c6421981f729621f4480e838b053e0de41b995dc8fa31f444374b578bde5872437c02500d21c844378841108613f43ec8053022655e477e486f804a01a439083b3076252f42a695112b1e35c46b685ef081e00bc307889d11462114437938b271a4bbc2338ef70f1214bc1bf961689174a240da443383ee009403494b1063210cc41c8843108a1f6402981050226122c3e8c0e1008a004c01a9608891707dca588ef11ae235b49c6849527e63bdcb12852f268510ceafd81f7004a01a439094b106320ecc1d894bd0a9a10c4219848b0bf304a48f8448b8a5e123c0fb933d086235b408f93f32c4a586a219c1f7296247e4a5e80250766153499e85f9076210cc218854f0ab6062c2d6826d074a588c206938d08a2211c3e88053020a47c46b58d6f1ada4c3c24a93f3091611843e688052c4a0114918801305e204040f3888716ad) (ReplayFast.packedGroup 6 0x7a6f2c3110d7e1ebc37a42f585ea024415d48918dae15044484a8b845e08d47b540a58886021490586992d7a42b48fb8a8b014a0374177807d030a06d400f86cb233d2a2e221808514ff42b49538441084a5aa234cc68b0d31299e56b8ad30eea2b02532ca6514ce2a2c53f832715012a2e19c832d1515152e2fe854a821f123c9269131106d041e08394f31c85041e0878e9d020e3c0a087c10b021e38b26dbd2c7009535e60d9830700fa47dcaa94d5587e61cdc9d94b3b8d821bd258bcb1704ee2cea68fcd271bad30361f183e106e20dac38b4c0580d230146938de51aaa4ec4b6e8d472d8a34b40158d911a96141424196531a3e10ec08b8f74980b3794693806f22f25b8c350869305be0b7416986a505c20ab41558447270a35e46e88e132d9610ec6db8743056e30a460287230656386c1cb8c0cadc742dc09396e2aca70aac15880e12ca537966f296e72dd301bc6de56e7a5ea5b960348d34adc71a4c35282ab056211040574d9189360ab41588d90a34b10548d256e1847e07dc2b981b8a9eb076ca7a56df87ee42fab6ec11f2d6d5b6e2fd83f326bd5b6634986a501c21112b6bc0e12bad4c1615782ab0ae64c12b61c2ad0562047407d4d918286040a6b0c2ad2d8604646b092d71b21349e0378d26adab0ab415596d3932a366619289aa9b0f0cec58d4d81867a0cac6044d2780da349c6c34d7f87b212d2693c06d1b0201a469396cb1afe4bd4b3e8d98ada31ffc0ca56cfa122210440c96ccacfb425442088190446157c01585f1030659f2b66c3311b655b2e11e963aad93060cb3ac0272ce95b1e1118d2cad8b08fcb1dc1f52c755b0e08281152d6e3642b60c3f325655afe09296b6a47b0ea415782b124795af634986a508815aee1f08102ad7304849bd56b7892a539a6c0c06d1b015ad60558309015d3e7e1128f9ea53b0fcc94e87390c695ace2b8928aad270444b4954778b0a16cca3b83ca812b025400593068a8f151c2d256b1a056142481956afa5f213ea84cd2ad213212daa9ac54d2a69550666995e10002550444e53a98ae24ea2b56ca3d27f215f40d956ab843e4902b54c32302014e669cc885f26b959762ac965cad4f00a46bd5611ac220ec2ad4c3092b515a9608196a3a59613fab3bd6770fa55a8640c9306ad3f19dcb4f54aba956227cb0b569f8e6e18d2b4ec31b02055a6e2288e90ad33045c25b56978602077ab4ac1172d271ca425b5475a5c621c4a3a48ad8d920b2a003c5ef080e191c45588ad102621240039306aaab153440c9554ad2316b41e753df844617c42ab93df08314e1e08a9219270e1f52b47c4070e92143422884eaa55b008c95654a58bee060ca5248b38bee22cc967529587d20f7494a568d844608a4726568b92aa06444b148a58aae2292292c5250a2e3cdab44c0c508c148a61cb8679245152d60c194b4ad0f14f46815685ad0a388c0138e4cad0b008c0108ecca0d3044c15b906900a55a0e0909252ad03089ca7e4d7b844e334a6bccd7b1af20bbab3fc22319a559f66d990912cf70cc4acc555b8056556aab4c02b2ad153061d683df07da18e4a608636acf3452406854858ab25212b3bc83d076959d615b8198ace710d471455839d22143cac1567188020ffc7544bbda80e0132584cbbd161216cc5e0447981a611e2888c691222159be1cb853302fd59aea6694510c69598ea0f84f4abeb10e4afa565d856e508ab28c443117559062bf86cd0d964f32b11d62301a158062288caeabff13bc22e48a5847217bc45254e58a3e5392afec5212045439e34a90e6abf70f9c1ee91ff22fe1342af4c24d052d563e18780e8aa2710f404380aa968f331c66185b3168d474e1128011210a01a4ac79085004a544caf491d32bfa409aaf4c0e10b5a598aa89d5ef1df5536e09494daa64b4c940804f05887210d4782550d8a465362a75c51929b14fd60eb85bca77f00bc93050d783ea47240dc91710566435a0f4c1f303d20bba867c053109f41cc91043fb90922052008c01107f60894afd4011a7ea0fec008884f00d2019432c8d711e2a3d2411094f8909f00449fa83fb287e01a40328f15044257a232cc06900ca3b02008c20127ea19d41fd80111ae21964af7821505420e5c0288069046a3e24a898f9324ee1c8c28c93948cb3009432c80691dea213cb004d71847e5432427c4351de9196610a950d29d5004651593f5287e080433a83fb004a0e94aff80691d9e35c40c1865900a61f4c41e83b30a9a047c008465987e600941d28105092a00442b8862d09a61114213869f02024efc8674011892a0fcc999965d002601eca5880451de2039c01796330022179c42786589ae350fc7678d6d1ae257fc1008675004a07fc14d96410a9a15ac2b883b32062210442188190fb2014c08293f32c72488477e564187e619d40ff863505360a8439b838b2ca157fea1f94eb80d253aa875d0eb039e0bbaa86c67503ee15cca8694e8ab870b5cb35558f80d201947a753f587f628ac84280691df528ae11295ee87f70fec91c8025044a563c1fd8a2b0a9a4fd2a47c1312b854fd61d988411002584c0eb81f5032e214a91cc069247128ae515802500d257fc8124a2bacb619ac33b8069145648e60328f4c945701a4515902501c238046ff8025086a0ec442187d900a604149bf817f17574cfc29a4a2b81c2)) (q (ReplayFast.packedGroup 6 0xea42a4947b07864e7c3358055044a5b9c636415198e205446348333159105460a885b31656081c589415198d6081c5fb403d8612437c3479407014250aca6685ad052a00f4b358043197e3ecc4578aa702a22baa0e3c1c7052a0a3c0218b9e807b00f42d383a91719071ea0380a107160c2486f868f28a650aca6685ad038e169c2d283a916124e7c1e18b8d8a9251ea584c3a901420a4c33580550a9251ec1e18b9b2dce01947d941c796be0a4c0e38b0894df29cc2d78a6e96c7501c0508309299a50ac04f82ab01f2514c86f868b0d1e2d8c0e18b0b16be0a4c7378c71038f2e342d785b5038d2e365e58a73066e2e325dbc5b5176d4c9656885b114c131c663883350696294c2da8a9498e331c41998a630b6a2b62638cc710b622cc2737cb5f05262c24636ca6d06960ccc6364a93a64a03ea536cacd15260cd45364b0b839a2c2a5b1c2e311a6007400b8b6303aa0a345af4b63803a005c1d485ad03a25c9c2d14b618b6a252a07cc30906d603e4b9690de96bf2d7c5b18d0c9617074ca3d4abd82222ae611b87291e611c5672184ef80da3a4a07cc36b06120aac191869523ee03e20e3ca5d16160d2c5b040f981f20c241b5832321ce2af41cc8e6f157203d434682c728c20aac34a81e90e2a1a749658887278e071ca3d81d509de0a4c33c867127f206ca277c30907ca0b1c15593c728be19842d196630f66053427795a6acc70e640f485cd259103e6184836b0646439c34682c7157a0e6496588871cde2ae407c93c7038e517c14281cf051a51ec0a683e52cc61ebc277972f2e62279c4f9846714395cc650a973106962572b98c4670696257ab97c911121e119c48b4e6fae5a453a6c9cd931a5604446a44d93823204346c94abd82ce05b455cd72f06d643141f383eb07c239ba527c36b0645291e5238a4f1572138c5634a4f89be137455e4a479492291c26d8a4eae5f0c241b582c72e5b1a34191572b80de3992b94d729275b019c9d657299cbe01a47d3572783aa406c2d094eeae4b0f0422f57238e52045c21d8ab48e8b0c2416386cd2889071e0c287448387071c0e15721a8fe4a449474caf876e162422885a92d1232bab8ec3a317355c6607093e6ae13013492191e72e31567eacf9276adef1bc485186bd0c6558860fa9612aac306a460041c38386007aa39c545003d1c3e3878762a8a3157ca2853d5874a4b8a9bdc55f0aae3ffa979d38d24c64252836d3a520da082a974c5f725e5461612d9708a2673ecc79d4fe398620c946464fdb89de4ba27e9c5f1030618448c982109e373c6c7d98f649f9310d49ea84b69e634254685883f07b24612685c02b2c412fee3468f3095f32fec02f8af896bf342c5ae85af16bd342e2da85b31a153ece7d98f1d0ab23cf27d9c5550aae3c42798c69d0b01173e2e7911e8a9307342a481889dc306444294e6f8646021424f92d2884f3f247378fdb084e3b84036933f1e61185e39886170e7251ca737c4271dc255847989133024e3f247378fd326f63ecc3038fe2a7c3038401b83cd008d44ae241958d27c139be2138ee1225642dc73756f586de0e6a213c4271f655bce9488f96a1bb088c9104427ade6437421391b71fa55bce2138fd322f244ca213d6f3022e109ab79cf312ac301b47e444279f9249dc41f9097226610ec28b8427096e0fdc3948fe2a8a308e4b3b50dd9e6239bc0398fc8884f36c40348e6e884b109c2128100a1b706f413a81e498030c1ca284bb186de05ac0a64bad868e0cd46004ae589ae456a571d0dd21b52b865708bad15c6138c5dd4ae197622b8426d8ae49763137426f8bb098170c9c1a083391815431eab090c72dea326aab0c7472ded54763bb96f2a54b0fcc95241ed83da5472099c1632ac100c609980309ec7147c7b14a35881e28d2ae4c52f2e39422e10b908a8a9715bc2a552f7810a4bda17ac6bb05e935860868d60a5a3125c96854e9828e572296dc23f29d1032606492da9b1b349c6c64e03980a380a467cf8d119d4fa62d693e8a5f70fbc97d571f810a4bdc052571d891e4daab51c0d32cdd49366d88143023a126c1ee96a326e148ae2c2844b0eaa493420a922aae372ff402f8afaae330134921929b035202a2ac6c3a72b1945b620a916cad6707eca58459f8ad65aca2a5c1870b3e152ab8bc6770e6e541495252c384a24b0ab8ac12724a55c4e0938054ae23090c31b43e987d218cab87c21519a5339e6728c810ee6339ab86c11925595c2e1179602ae1350348d09708a7370f841ee93a527364e2ab84c5890bde101c3235707907221149c557058ca60dec3b24c9f9942327c2358ca8ae07004c0244cad847632b2b80c43726815bfe7e580671d355bb6b768de6adfb59cc73a84371c4559ce21c9672adf70a2c8d856f986da0de40be56f7a18e5bdcb7ac7772de95bde3b78c98adeb1df468d56f38ede1dd464656f185c21a9422e56ef85120c34acd56bd805e39c2b3bc0252ced28ceb5e8a32acef59dc02956ed847208cc7b556eb9bce397c1168e4cadcf5af46f385571c995af62aa85591cb1568614595a0ad53125409184cca9234a3c92b9490ab674ca49c652a58e6e4a92a41c49b0752520aa79d4cb0c654ece2f79528a4b3050c9c752118a624842898c1cd0a92169a781c2172b65386e206845124b24e2a709c0c507824b6c2d3803f039a) (q (ReplayFast.packedGroup 6 0x5cc1c78a472dfe041c3918ad914e62b12709cac3157e16d452c4c6d81f231ac1b7803d0612518c16386cd0086015c1258c6c95d703e4635836f0612518c16386cd22122a5401e863300ae092c636804315d52a56635836f01f20c240828a9502e6518c074468f8d1e32fa6cac3f70c65364e3028246952b0414635836f01f2518c54a4d138a16457a5cdcf2700de3d2254aca95173533c66898be5ae563a3a54acc6b06de2a5401e80f9071e03840828be500ae0f8407f4be5820a56a4a2f93711b26046467881171c4638cc21a851917c9364e6898e291d3639947518e75087214345f2c25317c9344e03381131db933c608b8e2099b73b740898e6496972d2c2568b5a98e70f741f084fa98d70c2401e83992b9e1a2c6344a95807a03e4184836d0732573c0b3816d0d16518c1634a9186da073cae745a5952a169456c4a738eea2b72533c03b082655fa3a2c411079517a65478a9508e22a422d2c33514e50f0e4498592813f0fd4855403d878603e401e8043013e453c05086cd280e08f48558745250e5aea04fc05724a60f8496a9406807b03e401e809f014231ca01ec309007a03a2277c1c7247213ba0e3d2391c8500f618482c70d9a1b0c34686910d16501c01e80f9055605cc1c5816702da0e5caee81e926e21d9c6369057042a0a4c5238a672086041e7558f0b29f2402a01ec03d01f20c241558105038e169466d85e9280e0b1c3a28c6b020e1a2c366838b03d231b266dc1c7020a01522d2c1c7020a0f0c07c82010b4a175433c866318d933460368e4698d70c246354c6da8c603ec943940697df06140d94a6f87be0fac26645a5861208042d286cd0bd20b1a2d2c1c705564cf42d285e7285606cc9448185113516965f781c781f200f4142829314de0e2c0b38397042a0414aee80ff28c64dc41f383e107de4774a0380570cc208fc2d281c7022e3a8474d8ea30e925c6a0e3ce29038e38ca2d2c0110b4929be18480e90bd3041407c809f18e50f0e18483c3058e027c07c914f0bd229bca3145e9861231a41e1c5e901f20aac34586cd078602846368c7098e7518c0b38a6e87870a5414983c3280d31be1f19656988f28cc73c45e998de501c05085e90d1603e41558c47071a31c646992c898df41d418485e90d160b04074838b006a573a635d5a902e603a22f4c5e9061231a607082c6878b0c641e284130af92fbe5d0829a978b1b6c36e87b28bd317a45e245eb8ae617aa5e2c0f9229e4f1c1848c6d058d2cae391872120012a8e5508aab094e2a8a2f4c30921be07d4184914f21be00f459585e91b2a494c0328d5296570c24155838d25920b1a586d0ff2d2d00f62d6942d00792bae5558a8d066a29aa567cad319a2297a537c36f152500f607c8309007a1b34163914f188e00f4366914f072e0e3418482c7013e03e454948af83a600dc2d3415189a614fa01ec0f9007a2b3c586829314de22bc0a885ad28be0aac8e492871656028416081b32bb2494c00e8185165a2f140b987b10cc62bac83a4bc585262f145f78471155d2fbe5f78c478cc6518a5f7c39711361e9c2678d92978b2ecc62e820717dd2cb636e83712b9d1d1618482c70d160aac331889b030a1d12595c309058e1a2c5868293007a51140c295cf071603a2586c151115e00f4567829b035e0c245af81a3273e2c340e98a0528f60b1c01e82c10d2205444578acf053606bc9cf8b5f28be2e6c0b9972519b633c42328cf4961b1b7c01e85ad0612573c1c5803f01d2027caec947b0752169a567ca6f115e03e4142828d17422d7c366914f161a16cc6378bc506662b3a586ca5f165a0ccc5864a6f915e29bc1468ba116be1b348a78b2a97430db436f81d12b9d2cae537828d050a03e45e38ad3066631ca537c151007a03e41848b2b18d229bc36682c7013e2e844d681a7007e311a5d0c30901f200f40a88b2b18d229bc36682c7013e31ac4b48ba1034d31b61b79462974300fc5d04c6b9656081c1998a7a98d322bc0a8803d034606bc1498a0715964e7c634815101f231ac88483371a252fde0b6944894df31ac5fb8207178122be0fa803c82a300f40fa81508d1f22bc66141518d1e00f453781a305262d840a88c69807e51ea5b0cb61142905460a88b9b861203a25c6c06522492d8e71c806d1ce529be2a6803d250e472434781510b5a517c18482ab0366576400e8a6f01d20b045b187b1278e0dc43318aea96c706cc0c28b5f0dbe591a575c28d0f624f1c29f853d079e0b9c81892d108224a2c27f867b1c2646ca537c03d0a9a06cc0c280f914de198c5758b2b81424172584d5d3025d2bae2a6928701f529be0a8854d007a03e4a2f82ab11361b7c3458b5f229e1e9c92984cf1b2631c4537468f8a9a00f49cf82930787472483a4151807a0e2c2a6830902a20a4c07082c70d16573c0c2944482a305b40b380f902a20f9c07f4151807a15345af838b0dbe573c0e8829b047e08540e98167030a4e7ca2f816d24a60e5c0b985ad06120384b9382c7221256a4346868f0eca168c1e0938902a2291c533900b209a410cb918f0a82a305441e191d30b4b04640898ee68787071c74f85551ce9071e08b8e311c4e52ac7174151886638cc7518eb52e4639fa01ec30921be1a3c34594070142514ca1594cd0b5a03e45b195cf06de0db41c581c7042a00f40a885a70b4a) (ReplayFast.packedGroup 6 0x2ade53082df05ba0b4c3408605180a381c6e28e0b04c609541cd8383161d2abe2af8de2955330146e24a8f8c0a301415782ab03ae076c6d290f9036129d66b78a391bc529865478a7514c2380c9d88aa91a7e2ab60328d8d00c2375a554c0690be22a8e6a886a30d2634d42bc91ef005634b40fa954c951f29d433593b094eb2984351869305be0b74169923d0b4e29d430292f507ee19a485e8c0500b21bcc1cd82051b4a37147058dff0c460e0c0ed8b3d166e16bc59c4a759c0629d4530806f04a637fc9858dd694f701ac6c64a7594c229d453d96bf2d96380c91e8a8f1c2e37dc6d48df31c220ff429193de951f5b2c91e8a8f0be22a8cb718d6f1a4e47b40158da4951f17c491e8aa31ade2a3c8f6802b1ac52a8e6eb8da11bc637b46ea83fd0a3a4f7a547cd6f245d29ee53a8a610d0929d653086711b8a349c8bc8dcb1a4e373c6e88dbd2dc615546b285f1245d298633788d914c207ecaa685d30baa4ec40fd8a751a4e36340358dc494eb29d402686a505c245e4b7196d908be35cc64f81692d8529d6b748dd694c319b4333866f14c229d253bc16100ad298646c8a7700de298253bce03084e37046e28d2722f2372c38f85f10c1e2274a368d911b9929d633793b094c3380c6e28da520f6375a2cac51d0a423cd2039c0730b29142679485091e4d196653086591c39298632c806d1c4d297638b919e94b749a42c04a5987be18e42c043a186da0a341d0476786e21d9a039c0731b0601d46c744ab954612ac25684a9197512ae65584ab194116960fa85a494af063c4294a4d9eee35bc7b54a4b8aae3eb2524ce4b00ca3c3a522ca49148a12ac2538a5694932d4c5ad84a914c529165a58a5880e701c40398dc891bf00445c6488ba88e38d210ec21d15c5221610d8ae28e5707ac5f7470180ce019479545a5a39201222cacd2b1a6601dc6a1454f9c7e01b4747441b87be0fb431d41cba9a231cca6e84fa820f16bc80840f982e61ec41d0403d861200f408382e3073203e407081eb280d070e1ef81c281f30c2401e810705c60e6453b8309007a041c171839914b60c2401e810705c60e640b6817328be133c07c854f0e02072c632847118ed072e20d8309007a041c171839902da059c0b980f9095a165463189ad165e169413a8bd9039e072ca3d82c708ca1a4462d952720ad165620d8309007a041c171839902e603e42ca8471165116562568309007a041c171839b0eda0e640b6816702e606ec07c872b08e226942d2827b04ea2e246308bd726221e6c5d081cf039631746338c5f28f616d4a2e8369058e2314348888f11ae549c2ca943d076e138c2318c588e5711c4574470188360cdc152854f061200f408382e307361db41cc816702e606ec3808d0516b627fc57a86d30d5e0c041b0872b161633f42d9945b118a232c4478827101602ec677888521be062c0f148858d221b3422f8cf9076e1652395c3010612501c163818b0d9a33e42da945d1196202c0f147018836153c01e8309020e0b8c1cc80e101f200f4184810705c60e640b3816d02e6517c26784a901fe0f8402b8cf08b4b518c07f8cdb07c2015a2a7c41b061200f408382e307361db41cc816702e603e4a2f854f19b233a462a8aef16a60ccc5d4931119ba517446288d7286633ac3cd8ce48a9f0c2401e810705c60e640b9945f083603e42a783371895153e20d80f928be153c19b8c528a9f106c184803d020e0b8c1cd839901f2517c2a785a50b6a16cc19b945f061226846268c4f0d9a2c2c16345a58d561db40b3945b118a235c19b8ae70b4a1e6c62b85e989be0da4a1e45a5866e31422a7c337164d106e184803d020e0b8c1cd876d073205b40b3817301f2517c5258a5d158a106c5478a45155a2acc52b86ab28b6231446b9433156e1e6c558441b861200f408382e3073205b40b98ac514ba292c1cd816701f2106c3cd8a7a88371db4a2f85e90e322bac0a7841b14922b0c5638a5906c20c04a2d88c51196235c40593650c7e099486d8a7488371c04152871915d6517c2678309094e11c45268adb14c21b5426f943311b6237446f888b1126221439584650a56169455d931115522abc5648c731596117c20d88a90a9e2b4602b972895970edc1e093e315a12b260378fca958b2974184803d020e0b8c1cc816d02e60e6ca2f8ac50f4e2ac453dcad308e22b0252ec309007a041c171839914b71b0c6344a4b8b5a50b452e8309007a041c171839902da059c0b9945f14b62e845254a7781c24422525ce1314f6292c5964a5d861200f408382e307321b346344a4b8b6a29dc02f8a4a94b7296c9928aca94b72b2452d85af14b92b262d985b515912fde1f2940e957f15cc2f34aaf955e2b2c2388abe965b11c452b4ac5958a2ad2575c6af0d6a2b62562cad908e22b1253dca4d00be29ea083cc6b06de03e4184810707de2baa083cc6b06de03e4184810707c22bae5fb80fe952b2a54035806f1e99041e1848bf7020d142628485051e492a56795806d1f8529ce7a58a6d80de3ca2083ca9518d60dbc173803d01f20c24155946301f6501c163910900261b34575810700ae5ca48388049035218ec3428cb322ca13bc2aa8a6c948f05ccac5410781f231ac1b780ff01f60c24a3182c70d9a1b0c0459407092a44249b88a95165a00f482b8c6d256a18ec10a80e906de))))) (q (q (q (ReplayFast.packedGroup 6 0x1814350869305ba1a9417082ad05625afc5498df70e8604843948d6d088e2b1a556cd9115512a8e2f88605055e0354b638aa28d370abc556869b1c0e37a470c8c0500c23564b7191791afa567c70a469b855e1a6c55c8ac5159201846028da504422b2c2ac801095972b2c6b68a272dae04142189676959744b4b6e8df6959301a46eb4ab9855e4bd491e96e322f2380c55c8dd71bbe37546ed8d6708060e9c2828483022e1ca49bc4ab98d420abc34992f522f21d0c351869b0b02380cb7182ab157235b46d28df7056e157c3948c3695730abc97a8e0322f25b8c34d923d0d261a9422382e108c608e46b98ccf1592383c6ba8dad0a2e045c55c4ac99ae611446f98d690a16120c08b8ed4958b0abc34d8d2d1a7e34d46a58c050be218141118aa311b24bcc69c4ac3a4c64e3234dc2af2d8a5b2c06a8e032c122aec03496e51a9634e41d2938d0d36211a55dc2af1bae018469f4aad955a349c557d23d1bdd035615796c503ea0352556cd8d1a4e37f468f8d2700ca04dc35282e1076e118c15782dd029a1a8c3498d3f2d964bd422885811b4a380c2af8af0955301946c64a638eaa468a530c4831c351a6e69396dd1a8e36446a5848308064c3c602457b8ff60652157cdc5180a15ec6cf82af1b9e36f430282390d461a4c2aa857901aa281465f804122c10abe2bd8d9f1b8a301469382af055607ecaa681b10a9a36f410a869b1aca00a49d891791b961ca4b03469b855e15ec6cf82ab03f606c410a8dbd2a9a15346e28d272dae289c2188105024e59dc698457b9b8a15ec0c58d93180915ee5318dd103161a8c34985811b7a157c11182ab17060ab45c585f104460cc468542398d3615ec10d8a610472298e3028aa88af729842bd8605180a2abc69f457b84721a6c5618605180a085c6e242398d36298c11c8605180a087c6d2423994c61a6c7018239158a2aec34986a30af6380c10a86a10d4a349c9228a75155a5b8c22387430446358c6d48729158f10ec66e4ac594c6380c34d8ac3045234b2561c69b0446380a11cce0314c61a6c11c8abb8446369211cce031a4e19e43378a630d36085411c8aad2d8e5b8c92282371b5236e46dd93e51ac52ab611b8da0847308e40308da094c71a6c10a963a94c3380c113869a94ab30146f748a78b623b8234dca5514c61a6c3508693055a0aac20788a71a7e48f4b6592f51bde36947018a61050e0a4c12d88b30b1237fc33c8e0b0e7a1c8455d4a618d3629544538d3f25ea380cb658da514c62984351869305be0b7452d8dd70abe09ac12d8b72914f29544538aad1c05229e4538a5514c6096c34d82dd14c20b7c135869305a619d433b8dff0de6382c3738b76914f2954531869b04b6229c6d2928d102a20f45618e030cea2b146ff4ac3809e583a453c5f72d8a07d4701954d0a9a183444e88a7213e1f6410680052672014c6fb96dd1ac12ab6556869a95772f845ea832517b52ade306889d213e4882557d0bd1b492a3eaad8c0494ab2954b728a63180a17bc3028d270d360184551867914f753f46ae4a558d36301453196cb147219e452a955b29fa36ea52acc0529fa37b251cd23d1a4e45e460285ef2dc628e44298e111bc635dc52a922e9473301451c92bd113a2284422883d281a375484a8da294c729847038c051a4e1a6c5318db900d235648bc8e150e5255946f44a6380d25b2c6ac4a5594722aba529c76f138929468b384b6944b203c466945a8d37298434982df05ba1a94155869b14a2381c6e282692762095c0358d8d22f237dc51281fb1b4a375cb718d6d088e10ec15b8bd0944b0b7c169867f217a081234dca2500de1a6c6fb96bf27611a6e16f82dd14c209a47038a2504ae1a6c52a8a53011a1a4c35282ab0942298c9828dd7088e369421d8b6f17a2188c0c88be694c7380c2f78dd7245e15342af954d1b49294e5128a5114a5295633f8a8f1bfd294e6b6965314f529460378a24944f0aac1589092944b28946b28dc51a4e5b8c9d84a259b8a301430286a10d261a940468a252d6e372c3a18dbd088e5c8a512ca611b8a374c6938a252dba372a512cc051a4e1ca4abc88a70fb2486408e8d308d37298434d8dc5180a181433f85ad156e1a843498a2514a2294c6e587430e52289a529cdc5180a1814693812b04951a6e037869a944f2b0c5638a27167d294615682ab16022bfc192833116062b1c5134a25855a0aac5658a550f5a289c5128331066e2942512c2ad05562c6c1a48a528d372984703869b1c0617bc5128a6315762b24565c2ad05562b2c1948d8695970ab41558a51064a294a564ce030d421a4c0828ac30e8604a40958d3f1ada00848354abb944a0e046c64a6395762892038cd3f00e23632512cab7144a298c563c7ad0f3e2cfa531cab70d36298433f8a250b5a1a8434982ad0556289c52a8b3f0f4a1d0c2648b32944f1db416e82d3055a0aac3cd87a70f620e645b58b3116462da45ad832f19da298c462816311ae50cc56f4a2585ba0b4c56387ad0f620e6415682ab144e2c6c58f8b21066e294423b816d1449289e198834916522cbc529816d08ee289a563c2ad05562c741988b248d3729847038ab70ce61a6c6ff4ac581a2375a561c2ad0556467455dc2ad05560cac19e8b1a8d372984339869b0d260b7c16e82d304aa098c57e8b150c462c4c2d786f71631) (ReplayFast.packedGroup 6 0x69c0c44d5d806e00cc22f4d53806e593a6a8d5b32745351e644827717e12c6611b885294f7044c9564753892a5b0238ac52f21a912c60a19370893f15cc5998e2d1cf2153438a8d5d1d3a10ec9098117107220fc422909714f617fc24f92cb0ea612c4752475382861d4c2808531096e1c8c758475389f231cc22594831a8d127e2b9854d1cf22ccc7168d5d1d3a29ec24f85ff242620fc84b811708762c647528d510e2e1d4c7588d611d25354638c872d096e3ac428e8e92963315cc2a68e79166638b46ae84b11d3929ee2b98d530a9a39e45998e2d1aba3a741589213107e425c08b843b0e2a35442b785771d2629ec471814324ca3a9253dc5731aba3a7473c8b331c5a10ec08b854d242620fc84b8e931ac23ac418d832325960b8c1b9836b14f63abc2fd86690cc2197420990ee94f715342b98b331c5a39e46ae8e9d2426210440c88390e2a4f5453d8ea51cd214c433b93691631358628e96588963484c41f9097022e10ec24184b10a0a3a4a6aec7150ae62ccc6a98d510ade15dc818811f1a9635661f9869f0e6249226a5c2b12781351e9c58e868e2b15cc38a4b338ae639e42b785770a9a3a4c2018b331d3a10d428b9497075d2cce6a98d51206201b47218129254a3ac4599883d10c254047578a311aa635448644b338252354c1d7843101c22cca69cc75d26450ac6158808b27d534c609f95209a5b120c28393da9a3f0ffca624c5d98ba043408881091c51342643d921299fb1e8c5714cf988723bd2678c2531f612f1e5e38bc90eea2ed2675c49b0286476266dc57d24e606d2667c3ad28e532eea1580ac993f15fc11f857898ef3d4c08e8e9898df189c3cf874098db101c8d44c6b8e0e1af43c5873c98d3132492a4c67861a0a5489e4c638f4e0c1462fc28d2b353176a818e1d022e38fa62dc70d0e85316679385171e49315e4c0877d12fd099e3c6826698ab553c0f34c538066554a415d3d31055313e27890ed25ae14ea413c30f06da2b7c17780c509fd0d6e05a835b104d313617f81e310460bd2625c3110de930de07482e5073930d606695fe97df132459a4be78d5a1baa1acc27706b20e225f0c30d051e0e6a5edc16d23312f66182839897ab06fc0f24bd1a5820f2a5e7d0b5145d2f36182839a81b7036c01e41d18dbe07441774bcb8baa0f3a5d0c65b03a219825ccd1310b4e0eb400f4b9786b206f417c92c4972b1484b2c4b39887a10fc8eb4687a0024dec7bd4569805617c411191ee8acb15943438568832f00ac0cb4b1f80562c7a45fc21d110b221445f8e58966f2ce459b4b8b913a21b451a4b898aaa581a5c1cb0b18dd2dbe67f8d010efa32225b5d2a50ce62daa3dbc051179919163db864496d74ea49994b6983b652125aec5570c252d2e6838d090efa323a59fc2d905aa053259ec16f2899186630c862b07e12ce659c8b970ede2e5259cc7770ee62f2a59bcbcf17321df45e64b33abae40c41f99513250a134a2cfc49107ce167a598c51729d92cbe182830d03692cb61b5836f020518362f882230c192ca619e8994964f1b1c2204b25a90e012a591c72d0e66467a529c24328564b2c52989c096430dac84d460b907e425c42084fd022e1ca425a83d90c152bfe10b8afe8e131c248bf4b1f8ab2065a58ec1c10c8622e2050c0a1280d2c6e1b7814c963308fc33b829884e706f413981de962b120c20593408b4b07d42d2907d009a06c4366914e962700dc1e6804a95d31e5c3b2488b95d2222a587c06f1e9d2c2e1f792b925b92c0e129930a807700ec2d083c69603162457fc25511652bd6394956495e3030c0744aeb8be2089c8d64ae98452592a52fca5f04fe2a62573c36b0f520e72261c4c328f12b8e18886f295bf0de4aa14acb836650aa564c6c1290d2b1e155803d05d20bb4a0390a923312b16361942e85931b0c18582c8819f033c9d34abb818600f2211c423170d2aa6387910b0c712a8e3949578951f087ca5a4a7b84324db2431c3d90a0610d425743d588a20f641ea850b10c621fc272864127464ca41dc486390c64e8a53aca75006a00ccad84a75808e01240f8906e8d4b0e5c90846a3980a375a34dc4bf088103560c1855f0be24254b678d0a80830abc16f82dd0d3618fc13580410d465b14b1d80d51c0608543528d2700d2589c53d46a5855e1a8cb628e0300822aec5548d3e8d47010435282af0d46080453a8605158a2a3a53ac2af0d4616b402086a5180a004469f46a380821a6c35286a3180a34fc6d28dff1473096c11096228d471a941578605158e2a8c020c6a50d3618fc15786a30d260b7cb6592f5247a160470185ab008208545648a3914e92b2616e863f05be09ac11c869305a608042f386f52c4e349c53ad5691b49010634d863f05be1a8c15792f51c061a4cb65858105ba09ac11c80590536458c100804114ea32fa547c69b1c0634fc35282390d461a4c15585811a5a157c5478c35031a2d72563ce03158b01845544ab9844253da352c2af04721a8434982ab1a3e375c6028605159234d4b6596e322f236846b38ddb0e521d0c15b8c3a8d371a9434d8d911a3d1a963528c051c060abc97a8d3f2d8a3694110818304721a8c34982df05a62ab46ff857f0dee156498f81d716be48f42d34aad8b5a0042352c6050d360abc35186931b22349c5568d3f2d9616046d2855f1a4e)) (q (ReplayFast.packedGroup 6 0xf7cb7b8e6f20eb285437380d4a0bb1b74383919e9f6727042d789ba9cdf3ecc2d683a91cde0f3c70c504d93aa0cf44c45043adde44345fb4e199c322732737d4551f6616b41d490430b6239ba821c5ad002e251c2d794151299402e0488ecc9f670d3c3118f1e9e830164545ca8b1cbe08ac7264f1f87be0164b944f0b93a627543b789d69e13315c4b84eef87523ec42c48fa49b3336644a74ee1875a00749ba8df38d7e15fa1a7c3a9069e0eb46f985a31dde3b841d483cf139d3bbe97a91229dc34bd46f98de89cdf0f3c4e64e198b5e274a70bc01d116e385687881b09c27081c4bf4e11942a2834707c5b31295382e12d900e9bff0fb41ef8639050a3752379c3ed07be445c37986bf0c6537f616986930de537ce1a7866b075237be1e789d09bd30ea46f48def0b1201a47f24def80d23fe23afc75f142137a61d48e711bd239f26f5c96912ca16cc49a4de9ad7a37862fb825b0b1231b26ccc93d0efa25323afca0f0efa26f22cac9b313a61df44ea434f8cea03541f683eb07ca0d3c16d82e70db61b746668deb143628543a487750eee37844fd89bf22ea05ac1ce434f869e165497a8e728b2b0d3c33a83ed07be496c06a80170b2a09043af8d99050a0a3c4be805f00da24bc71c81670089366650b8dd5137e50ac59445c38b8601223afc34f0b2a09041f683df24b6393413680410cea0eb41f2927f0c5a0354502875f137e366450a877714361c1c96590f52da53666a1586bd132a467c592c70d1b311d7e1479453129606444ca459584da010433a83ed07be496c1d586370c724474386896713560c9c19689bf28a626521a7c3ed07be496c1a780691ef10d3e06a834f07ca0f7c1368041075a0fb43af927f0b2a19d429f89fa8b2b16547f885291e6d1d7e1a7826d008219d41f683df075618cc2b8911d0ebe035400b82011ad237542ec8b249ad3080400b8045061e30da3afc0d507d60eac00b83e5075208046b48a8f0a7a375402293c5278e198c3af84fe9bb7285c4ca8331067a26ac4df836b1bb5375650b8a150efa26fa6b4c5d922b21bd2547ca8f13f50d3e13680410cea0fb41ef83eb0756005c00d8dd50c6644741a78201008a04046acc3eb003605840814a8f942e1dec50a434f869e041408c8113151e35a47734a8f9ad235621a7c34f105a1f5c956434f81aa19d41f683df2596377c18d8633046a0d3c3918a8f1bd2047c6ac4de982522452547c23500460fb41f2805303061f5c40c8a8f04164b0c8014dd5846a008c1f28dd500a61f5c41688190e3219d41f5801b1bd20c6c965888706a22a3c1b9939302360adc9918eee9bd309b40208de89bdb286c3bb8a149bd30fac00b801b2726040c698814102c249ea6f1c98f0ef2266a290c5211371377e50d8773142d376e188839c9bab0fac00d81052725374e96591829ba3274c23589c89b9f36e474c4dcd87d60f94a0f84fe9b5b011402f8663125d277e0e485aa81ab03544ef8db91b59372e36481b49b7301a40368e489b5b03544ef8e9900ca3d4a06acdad1b9a40f46dc83df00b208546e590ab01aa3e4a6e5cdad13be372c7a94dcd9b5a277c7a992f51b9701ac2134dc5a5ea0e7a6e0c9871b770cc44ce4db99ff636b6037842725ea01bc21389df07be016485582151b5201b47b480d51e3d36a60368f409b4b3694193832b12d536964ac83351385368e6d08959065a261a6d0c327064a25526c9c8ef064e23aa6afc8eb120a023c4aa49df93be357c6cf8e7e9abf277c0348ffa93bf0f7c6d883a91b42277c7588d93084e005ca7781f51cba03446af85691d6936860348da09ae70a0c32f4d5f9b26109c4ef8eb107523a3441c8845281a3adc3358839108a0ea47468d5f13be3ac46c98041084e0fb400b83e5281a135475b85850cbe53bc8648da293bf364c21383ed07be005c00d83a90b5a00444ef92f524b63a3472e802b1ae60ec441c8845040201149c680e1280e3aac71982b7131649642214d739b26109c02089df0cea16b400892f507da0f7c92d8e5d005610c421a8ea307523a346af83ed07d60f7c1d683e5250215342b883b323be20e426588450a5e4e2c2288eaa93bf0f7c4ef9179217e35cc4ef91791b26109c3a083df2156015c85f9179002e480c1008443058601144f3898b02da0cf44da49df8b5a364c213801100820fb400b83e50752357c7468eb513be08549018201008a038406f8e33005252f421c8839108a13542c28da52a763adc33790e30cbd369600e83ab0a9a157c2ad8e5d036a591445e89e5128231561808c5493bf36942d68d93084e004475a801d0756005c1009445008a3974070855f1c66258c4a38439031a277c4c886cf088936962d68d93084e00441d680171b4a08042c0804500921b2c35f80e1281238cc150843902e635f26d2c017240607dc2ba94d7291a0b1a6d1c283298136866d18eff0752005c6d085ad2b7536866d08e991b2600442134da39b4228ac74c4d5987d61a346ac4da1829e0f7c0278c7700ad364e03383df00de364a6cfc3df1b61364e6d88e989b230c944d74d878bde58926bec9dd1aea27926bbc017282d35d61d583a908ee11ac47993c513b135ce21c84351e1135b6233847511e935a600b920300360384a46929a9acf24344ce83371385359611195249ac7037401c4ccf8346007a0c4c01f199e) (q (ReplayFast.packedGroup 6 0x2f341cd82d704c633c44bc819112dd0b361a783ed21520f7c6de8fa71ed651c40f3c0691cbd07860f382cd03c136f6854834f0de60c546de922f1376075c00e81b312b2063c7b54991ad1606340c789909b7b0d3c6de8dbf073e0f941ef83ad07da49fc85480d521b600741888305165e37b47b550a9869e09bc7d685731ed642a430f862d043e259a854c34f04de3eb42b886f301aa0eb41d590a9258a27549a085d30c463c2c4ad90e1066a267a9a0c0d50de609bc1a78fad21522744962c34f04de3eb406a85d90baa4b1454752d193560cc44ca52c5862a075c1a7839f002e4a160b98044a15326cc8eb85d91ba91bce137834f01aa0dfc37992851f5a42a48eb8dd50bb227428ebc5d50ba61652854c31503ae007485481b503164a14379826f05f218140f38807251222049928565141142a6942834f01aa1bcc20d83ed07be18cc1378fad0cce0c540eb83eb003642a496292d128564c9450e89ff23ae4c9c994d2cb02054c9606a877d065648e496ed2cb13594b4606a89990ee60cac4cd92cb13094b163bf92b928562662961d2c314421de44ff52c38efe1dcc50052b98efe1e0450e512da25a28743c089fea50b09fc18a46f384de0d3c06a86f323670e0c7d646f3869e03548d986f305561b24942919f0e0e1c349458327135a1ddc4d8528ba51625a43138a14a5171ddc8eb896ca50b0e0c6df46f3869e0354379831503ae2a2c8d9834f01aa0fb41ef83ad07ca45841c18dbf1ed649fc6f6cfa9075614646f68b270756006c1d480ad015e4f140b789fd1afa477623389ea9bdb3ea42218ded1db146ce18a81d7069e03541f683df075a0eac1f2801b0db61af48449289227e0b4c545927f088202b41c18fa91db23dac6f6c437056e262a545c01d0ae606d2351c6a312891bce1c18dbc8d471de44a58cc512a10c568d986a30de6422494482d3062a24e48ee832512751a8e37991b31516264c06a83ed07be0eb41d583a90d4637b4662905b06f618dc2f3936124fa558493d878113f613b44f7846725031a6c4f1527b935a49a619289969bdb03544c986f30d4637b4934894d0bc6274a934c77712a2178c4eb4ded87da0f7c31b91d714291a8e37991b301aa187c6f691b3132618141d586dd0e0e1a8c88e46f38de6264c49e89bf24cb178c4d9522f8c4e26fa34dc6c70d3546ce379899301aa48bc8d992499baa178c2ca5239943e1dcc50e522f8de6264c06a8d991296477e2ef893e95170d3c4c98a8b126e252c3338cf0a3bb1b6c1f683df075a0f94386927f2cd1475e3be87771442189c50d517f81aa270c4e0876f0ef6271499389b895171bcc4c9834f01aa2a2c8bf91b319e23c228d9c3ed07be17842ed8632a35b25c4678c25b19e146761f5801b024a03f2545c0d5069e264c379919d15160f7c1d683a9235a4b2c6d89161137e25c44e28667224233c432189bca35b467406a834f13261bcc54583df00b2300431396d3137d46a618a9088a2cf006c1f5810295170914545916722ea25644b48c010eee25b49658da312ad46760fd8992a2c30e0c1c28f208de7264c1a783ed07d60f7c1d586f3061a45848ba839b073e0b9c16e837106d61c5c88e86330bc607ec1ef8017048a460e02b816d008d45fe1f683df07ca199c32f85c50c6545d61f683df0c72175c20d51618de60c344c9834f22c20e6a8b3c3ed07be17842ed8636a2c307ec16e82e7069e0dc41cf836d07ca459c8b083ad07520fb41ef927f05ca0eac1228057217e513c22f913702da59428b0c3ed07be18dc2b9916112cd459e1d683a90cce189c890916712ca25b44a9864319e1459e0fd916187be3d02379c34f003a45848b3894b0c4e187c49a89470366514c49c81931ed61bcc1cd5167802e47328b0c993069e03544a7894b0cce45844a6876f0ef625444a283710ed213b44a19147061e11bc474516193260d3c4a586670b8e0c444a4839b2b365074379893712a2190c7d8515f8ef626e2896c77d0efe27f287cc467136d438e1a790db87d6006c737cb2d0735318e1b58102932709bc7fa834f00de3eb24c1c98113061dbc4bf46f386da094c49b426f869e16b473786f31326436c313861f18c60eb400e83a9141e281c4b485a3223e19444a681b312fe063c1378f6a98c71bcc86d861f0c4e08e473785ad069e0fb41ef83ad003a0f941d490e30b6a318c36e870724fe43d40db90f921ff193c2d150f987be3d044b24c638c3e189c06a90ff0eee43e4896894918c62fdc3414c63861a007463181b72b4144b61d683a90b4e42e616b90b8a1ff0eb41d48a13223e254287cc3ad075226f488f893ca1c7187c06a83ad0752280c2d185a70c9e0b5c1718a0b07361ddc4dd50db8de60ea42d683ad1cde264c86d90e30b4619442d381d7003a005cb9350e38752283c2da8a031796273a86dc9930de639bc2d680d521b6283c3af8a1112921dbc8868a12a1b70eb41d485a3075a0ea488f864f129a253c3b78950932716b41d683a91326169c16b86f8a1530e0c19e8f6b141206444a749938b5a22dc3798e6f132642a431386bd12ca33f419c89bca15316b473780d5142242a45098773216a26f2854ce6f142216b41a790a9283a26f2854c8b7067a264a83ac4ed08b51bce2d68e6f075a0ea450685a705ae1bcc83a509383560812707ce0f142939be73785ad07da) (ReplayFast.packedGroup 6 0x194c8d8453981aa28743bb8a21257227fc62b853902ca436e02f89328a73017c49984f10a7136fe06a8a1d0eee288495c89ff01223754131900b11fa05bc6df8c5700be24cc1be80c109e205326dfc2871b7d402e0698f7e814337540508f7f07be5524148824f217e45826edd0431bb6438ca1590e321b6266413190a91412253c0c8900b062e1be44ea91078bbe285a805c3ab201643fe3608440a01723f400d89e71976402a854c3ad2151438e13180d5075a0eac87181af0d7e26642bc85d31bbe36468708d90a1c7007494481b521b742bc4ea4ddba08600746ed90db036e06cc45b85e1142d436e00e90f1251206c2854c6bf0b01376e821896b04c6376a821c2630e81376e1ef898380b22a2a473c8e7130535a61318b2b01a9239e048890d01aa0fac00d8cf111ce245c3c087771226246c487d06501f9239e048890d19e2098c06a88e712261de4635891a91cf02444868cf12976239c25f890f07d60f7c1d583a92c660b6422f8469122133c606a83eb07be0eac00d891909a61df448b8ac925121b044c9c0a90889260e13180d50e822cac48c467d80360fac07e409199e202442b2c17100360fac2b24267942a286c3b78a168123099c06a867d1ad2260c4c9809113f6286c2648771142d264e133826313260352048ccf10cfa058c1f583e51ad2260c27d816d04ce04a456289fb125e23e44f189951436024426f8ee89ad3099c33e826301aa2a3c3a084c913f6285423889e29307098c635831107be099c06a83eb1676132c4c1467d9bb633c4133826301aa006c4fd867d015202bc6b48ac90d8e1cf438390428cfb376c678867d002e006c18280db249e4a6a821ca1b0eea28526edc3eb1bb6098c1ef8741099a1b1c1d584449bb7099c06a8a8f158a245450b8349132935a606a801b015202bc0b98ac9151d33c6133839f07be35a467890ab208650ac6ed504387be33c402b82671ad2285c06a8a8f142a1dbc50d837125964d9c9684f81803a0c44b224d69873e19f42d68b6304c61d041cf867d216e35a26e5c01d0d8a372a545d68d15153dfe00b80449e830fb41f28f1f86da579a73dcdcd0a7937b60908123073a50c41b594649bd70f7c02b426784ce2d841338cf18cfa33c41cf4dbf8ca61a02678c5ad16c7237c5b14b6187be0164568c293073d099e33e826304ce0c442e38ad105265074acd8bf70d012b4633e82670bbe1b6c11c8ad10716483a568c2630cfa099c2f08455003a4dd42e3831116c25074acd895317ee33c2133cad108aa19f413180d5002e36fc14a866f07161bcc4b48267250a2582133c7750ef625b4133896a9b7f3c7c568c26305262b443a09179049536f602b824a95a30a4c11c867d04c603541ef801d07561a04568826f0dba0dc4886839b179a0b64187824b217e45e412381b50aea467c223875b14d12b461ef817115a1312e27890ec96c35bb4b754a8b9cf608847bf467d84c603541ef8a8b1bce2d8414980590de619f418891170e4225aa33eca8b16c20f7c149805904c61bcc891867d12d237ac625896d1b5b0eb41d490fe9897098c5458b6105260f7c02c86f301aa0fac00d876f0eea25ac4b0944327252d861318685151519f61d683a9223e410c14a867c95172a2c5b0828512fa0a3c00b8dac96c3098c1ef80590de6259a545c39f2e52098c06a917913271d044c1cb2b142d1bce11394008ae328143048a16869f2d84502426384c6264a18ac1d716590b360b6804484df09bc1668a010ede27fa166c7750ef62882137ca1d143e1dc44fe42638de615c41378667059a0d3c06a8263060a0e6cacd837119e2260a131c2cd0de609bc11c8263062a0fb41f583ab05ce0dc41b5871722390c5613782630baa0c540eb834f059a005c1cd830f0095098e18a81d7151609bc333834f04c60994678897912de06440378f788de709bc33382cd04c60c540eb834f0c4e187c379945313223e0485c821904aa254c35cc36d04c115c6166831121c509be16683ed07be09bc3198571189609bc166834f01aa2a3c1f5801b073e44dc2b2c16b01f909be18a81d7069e0f7c13786f31e82259a137c2cd289e0d3c16690b9062a075c316933d04de18141f683df075a00741f283a90bce36f42d5932306da566c5e682d305e22cbc93f8995140a0eac0c886b90aca3dec44687cb0576023421b89e30d8e111a6dec31503ae18b499e82cd069e0fb41ef83ad07ca006c1b88707179a0e6c54582d3061e49fc92a80ad140a265447c89e30322402a596c017075253ba529c27b12b11bce00e9488859b1bcc13182cd04322562166c34f059a09143798263062a294c13a897094a7294c0d783ed165a0f7c31986510de6294c0d789bb062a09bc0c586050aca26f4446880f2512270418093768ca30eb41d486511a292cb6379922e94a70b3418a81d7069e0074529862d220d294e18a81d701aa0fb41ef801d14a606d454586232dee3752529c2cd069e0912166c6f3137e1bcc18a826f069e294c166898694a7188c4dd82430322214c333826523590b3637986271386090c18a81d701aa294c6b3801701420112131c6f3062a09bc1a780d507da0f7c7d690a91b7a18cc3338fa7059a062c13189c3137606444c3942b0e4645fc7d48069233a397a131c3eb00362cb48548dbd069e09bc7d683ed07be18cc16683150cce)))) (q (q (ReplayFast.packedGroup 6 0x410c80590e31306024413180d51386261c6f3871f1dce023c04988ef159226d2854c73d137d410e821810d0d7a1b6c050810507d60f7c00d963305a6470c8cf500b9306043405081050036402a39dc983021a0284082801b0e76402e0578ac901511cee048873b2016270c08680a1020a098c06a90e316551cee08680a1020a098c1f583df0d7a1c1c82e873b05a658ca805d0a92015438e1f583df0756134c861c6c1088942a61a180a0a01702844c18feb867626626edca170efe27ea4c1d289021b006c050810507d6040405081050122098c06a801b1bb60f4c0868d6d0e1a06bc9b180af13060aea086c0d50122376c1e980a1020a098c00d89c1138a1dbc4e1870d035e4d8c4c380af02190f4e95c83d29bb7024406a83ad075643846ed8feb225a27048af89c29fd70284082826307d60f7c36384cd0e81376e05081051b230fac00d8101189603f26b6d2390efa1ddc5104d698be248d48bb4c57936e11ac4dc490f8d8e0eac220410d8e82035404880a116c604141ef890f138a1dd44dc84bf136a024c62b8ebd021a015c7114c5780360fac07e83ab075205a49f9845f1ad92d8e11c89be921f1c1c36e810507d60f7c00d919f0d8e243c266498381aa0eac3bb89830d8e11124c1c2630e82028408280d507d60f7c2668983070a0cec1948ebd1336261429790ec930704141f5801b121e239e4f4809313350aee19d8996835f1b248a840a18122098c06a83eb003a239c15d8d690142260c0d78b6318ae131426492b90dba1c1c6ed89fd25a208e48cf90f71b9606dc0fb8d909bb7035404888e7057635a40508983035e2d8c62b84c525721c1c36e878113f608e48cf8dcb0bc6272a62bc01d1baa49248eb81b496c706bc4c18d6904c60eb45b185790d8a315c4cb833d1439369610392dc98af098c06a898301222d8c1d685790d8a37546f38d692186153405083a90efa1ddc6d289e7144208540d58dad0c2636643af889d0b6621147f5846727152d8e0d78983014235a415d88e70122098c06a801d036a06dc62b8b630f020eb41d4911f098a46b44fd89f9052216bc8d94c57835e028400e81b7036a260c6b482bb11ce098c06a83eb18ae131426489fd25a20a446c8d16126d6092a62bc0a1035e00740da8983036e024413180d516c737541488684835f098c06a8de70e4206ba2b3c3ad294106be5b180d51306024413188e7057635a46df900b1b32028450e8c57035e159c50491610b6a08f48914b63a01603546b4898304c6239c15d8dbf014200742d68d910d9a06cc6ed856722c208f45b1500b84c603544c188e7057635a46df8de7014206b40d48da50efa281c30489689b23239c0508017229e493a4c1c0a104c600746c889830917122c70ac3ad0d7e174c2bc49839ad20aec473826301aa260c2628c6b0e79260e0508d692512260a6c8d28928aa35a40eb90a90142260e3508b2921c51a8600e8e15036d0286350942b0d4235a415d88e70122098c06a83df1b221df46df80a1130536fe6df80d49b231a846b482bb11ce098c06a8d911b7f131436491012571364606a82632016379a350c26301aa1a849428de720161a846df854d250a239c15d80d51ad244b426086d1075a0eac3be87771332364451052858d4235a415d88e701aa1314942934193f64b463c08a14a50b03546b486a111ce0aec26284c91b7e098c9628781132e4b440c88193250a25a4148824f02564582968c3df070a4d3c78852c593ba27f423a846711ee507c4f552b9a57228043bb89fca5731e043bc8a1ea50b25143c0894ca35325143bc8950a15346a44a5473d94361de44fd46a1a1521af447382bb098a35a413180d5250a1a8439e52858d7a1b6c8cf8c6b0e1a378c19289a5233b1de44d850a99bb6275488e8a169b7f35a415d88e70122098c06a919d1b7e4a14854917f14094a166ea8d9924aa28243be8a06a4ab175c1d1519d875a13148ce95d1235b27dc3c08a06a33b42a44fb877918d6282a6dfcd6901aa36fc504877d140a281c8bfc9cd223b0ea483ac5df079d36fe13180d52152379c6df900b8e4228726dfc0d504c635a485481d711ce1df44cc8dbf067225aa6b4c09111ce0aec6ed89c3099226d426289b9223a35a40488ddb1386239c15d84c51372402c13186bd0e7a1c344ce8da3236e0932805c09104c60354364942b0e7a27043838775138935a6048826301aa402c6b489c2a017402c15d88e70122131426489b9136a26fc048801d20ea11c44e090e92c2941d60489075223b11c44e050758bbe26ca805c2bb11ce024413180d5075a402c26286c50e7a26e42bc8707138a1dd44df85d31381402e04889c31bb7098c06a8d698e42379a15dc09104c60aec6b487411385313e2f289b2911b1f2c4db42bb84c6035459582ba8f970eac1d490748a7342a44b38a050c12379a15dc2630e82376c473809101aa0fac00d92b9143a27fc3bb8a210a72369415d856722c208f409792cb189e040a2b3d2b913fe05bc80588fc8577062c50e82fd1baa0eb41d481a903564484148899914121d7c35885af0a82159c44687cb05760e0c0468fa9088610dc4f34da584c6379c113896a98af035450e8777144202441d6801d075606cc0d886cd21c236944d7453984c60f7c29c8983930625aa29cc0d5143a1ddc51080911baa36fc148853906f6) (q (ReplayFast.packedGroup 6 0x98c142865f0b8218cc05a8263051e3e04126426384c602d494486a084c702d40ef83eb003650ac13392cb1102077c05a942b04ce4b2c13141bb816a077c1f5801d0036174c1498295159606ec0b1932904cf25b41a3899a8377098c965896d0696246a0b2c16702da19f205ac0b501aa0594547826702e236420b2c0d5083a1dec35d80b502ca0fac00d82930b8e06ea131c263120a0cdc4ab426386960cd448541bb84de25849658335134905960b58163151e244c149834b12c102d606a841d0ef6077c08689c5137202d40b28d90816b043420e80d50ef626e436a88ef104226740ef89c50d76249c32981bb06c202d415283031baa09b436982d11016223449e82910516098c4ac488d86061b9c0f246539baa194c02f8f089043077c08689c521da13b423789b68dab035420e877b021a26e40ef882113891aee06a841d0ef6077c08686bb138a26e436a90ed09da26dc23788ef104305bc6c846d5821a1aec06a841d0ef626e40ef89c50daa05bc477846f11191b560868d668d77035420e877b07d6006c41086bb0daa244c440c16302051b560ef816b02e2240448d89150daa017c48446bb87d6006c35d80d5259609ba410c0d5083a1dec410888911020d244c7488182d62202444c36b17992206082867c9043077c19b89b106e22f341a489848dab0dc40b980170ca609a40e28044883b077c08689c1143e0dc420e8305073604344e0841d060a0aac0ef8a1f06e21b7406a86d502e205b4547829524611b5608689c103be287c06a86d51b222a3a36ac293051a25a46d2897e883b04344e080d5132e1074444817110422a3a20ec997021a27040ef8a1f06e2035400b8897151e44348e6839a83bf043406a874703be09bc133841d0ede270436a89971102225e0b888898692245a440c0d50ede265c1cf882185260d1c4b447cd85260a3470989688dab077c08680d5083a1dbc4e0874704ce09bc182856507422c8406a876f135a25fc1cf8293040e25a220ec0d503be1d1c137810d07d6006c4e1841d0d7705ac2e3c17101f9107606a81df0e8e099c137810d1386107418283a11302171c9b3913706d60a4c4d786b5840e25aa2e3c0d503be1d1c13785c707d60f7c0a845c7883a005c2b185c72aea011a358c3ed07d60b9c1b58a5c8b8f03543a381df083a158c13380172825158e1d588bc883b077c06a874704ce10742b185e31e15158e06a81df0e8e55d4785441d965a253c0ef8a1d13321ac417b810d138603543a382670b5a107450481911e161724508854126ee2014403888f11022c744608563130218fc302828d0d0110760ef80d50e8e099c2ea8f0a83bf03542ca81df0b8e239c4f192890d6a266435d90b51bca16b420e89d48d6b03540ef85c711ce278c35a8595216a37942d689d1083b42bc2e680d5142e1b5437e8995140a252c50682a3032215040df8821283e27bc20e87cd11121c842b14821932a313447c45c7942e1dc44fd41df8b2a45144ea85d322fe16548a280d50ee2077c4e588e7138d077e06a87710b2a0c4436a83ab0752272c85a85ad0b8e17844e7893f037e4a244c482a305e606440ef89c908be507c7ed80b311e224a417a83691041077e0c882f3037e03543b889cb112e203c23481df11e209b45234897912e2c7462f89728b2b04344df8273a23a26ca086c0d5021a1d1c3b98d6d1bbe44744ea410d86fe03540868a21114e375450e8983141209cc2d685af1b5a1d7a139c10d14420354453912d06fe287417e8983141216543e589f31baa0eac1d48cf10ca622e47848897101e11bc23383cf11fa279c2f188bd1b3226640c8827299e3043451080d5114e44b450e87cb13e60eac97c89af08de119c47e89e7117a0c944cc48b99baa18fc329864f1e121d7c0e088b893070dfc45389831591312e00b80488b7f16fc6d64ac98b2a03524c1c8a701aa0dfc6ea83a91795229e08688a70ba6285a453c10d114e285a473c3ab00362b243608b3b13060c2c4c948a7821a229c2ef89d4914f043451088e7142222dc4ea90af1332282400e894f036a229a473c5c71b591dfe2ef946e821b03543bf810d11ce4b0c6ed97050e260cac4d248e7821a0d0c9928cf111ce402c88e865113ae1f2cb82868d0df61c4ca439139127e271c4e688f11392267c4e782f9037e1ad405b86d9083a0a941ab93c891cf03541d683ab0d7e174c8218dde821b0d0c99280d511ce3b846788feb021a377c88e89d6821b0fb41f283a90f96312c993810d0df643fc87185c10ba6197a87fc3e51aee44742e6946aa1c718fc4e8893f138e27344e4899f0c9e1ad420e82a51122273a7f5d0af13ae0434346913913a13b8606a877f2586376ca2a90e31dc227dc2e9cfeb0ba5438e06a8ddb0bbe272a770c54d128a007445b8dad036a263c45389f891cf239c8714cf187561b044c18cf10881174e87885d31dc1438e8059324a087438419589aaa0174a2459448e7a64a44744734feb8c4638524c1c3ab098243fa473c97300be24a239dc3ad0752273c890893e84c7081c78441bb837603546ea83ad075216ac3af81c1037e3c246cc837b2df504361be946881431b3c223409193c6024c4ca408f81aa098c0508105021a1cec4c1900b2086438c6f3808f14421c7c773844311cd023e06a9043011e02844c187731fd5023e0508105021a) (ReplayFast.packedGroup 6 0xf941f6865f1c160a3c4df8d6f03522ca22b3d00f03ea35ba17cc2a507da0f7c3198059059e0bce2b88966859f3ab48e9900c854b02841008a17075a0a941478c9f137e1b3459442a5942e0fb41ef863912ce159c1a38994837b0eb435486b30d561604503415581825482050cf7f0142024c17c8397054a2cb433c85ad0eda0fac1f2941f059e1ebc3cb84f50b7e055450089eb12560da4271943d11ba202404987af04da07840c5942b131e0bcc1a381e512c206f4142897682ab055449745bf81822c6a0aac15500be237c1ef89ef12fa137414280591c810b3e0508093165a19e4167941f13f627bc2358a14859f507c17c82a50142024c59686790b5a1db4136879d142a286c2df83010d56516c37e80c1118a232c5d888d71016135c0f282cf0e9d194e50f89f508ce27a22dfc0930eda27bc50a8a1b125e1aaca2d86fd06d2138cb1788c486670cf4195898485f302840498b2d0cf20a7c15285ad0eda09b41d683a906661ed482d89bf142a283417c86ab28b606fc45a433384da0284049876d165a19e415283330f2a1b6c02083ad07561bb435383ed07d616d638b85ad137e286c1ae8c4b0b9a28340df870b06bf054c0ab892f01da2452199c3ad0142024c59686ed075619e43dc90e106be0eb40508093165a1bb41d590e1133a005c6b383310666261a1afc0930dda005c195833d068626144858333a856453c8b8430ba5961ed2152cb2d0142024c33c894a852724e419e893c850f4fb40a640b3875a37ca050c3ad0752253c1438a0905260a9405988530b62284450b85a30ce20282059c2a5050e28240598a1d129e0644a168998854b02cc50e910718950a4e14380b3143a00740da830b0d860a4c37a8679142d0a4e0598a1d003a0a1ca1681b4850f02cc50e83ed07be0eb435f82870526327c2bc92e71c2d0a4e14380b3143a005c2ec9070850f02cc50e86bf075a005c2bf85d9009102ce4a785b501660a1c4c081bd142e1db413683ad075219c433b867927f215e41d18a110d52062c2d98b0d28b50a1e05985b5003a285c33b82870cf2159c0d883a2816716d437183ad0756035408681df138628841b880b3051a0a145478dff12d60a4ca6b86cd26ce438448c8333135d0a4e1f683ad17f6296486086cb13e6119c4f340b3821a270c0ef8a2106e21b742da894f06021b4c13683ad003a005c4c080a1037a4be43b289af0d1a0a941af8a1714b60a4c2df818b29ae075450895cf0b6602cc41296968b6b1b8c32989810b6a035408680a103be270c51092f9135e1ad41498a8f264e436a2dac94f0ca626040de8a090b6a1a82329c94f0ca606fc5088651142d194e504894f0dc616d432986a18eda5174465880b060209b40f246539412253c1d6801d075204340ef89c314420a34142905b0bce25ac0d98a5686cb009c1b24609944e4dfa1b0c23b06c10cd617083348bd3045c7d045cf86e21ac22e3c4711ae9020e0418d628b8319c43524595a75e01021e2c037078915161a08bac898308e4b6a426f804209ba256c7710bd111563d49442883b1af467e403b882600ea20dc3712b5d024e38c8092857f0aac6bc403f807e0afa1d0c0292c210d9611a906886c30084b0e433585b24bba188c1fb2ba90c0e1f192fa85ef0fccb8b410f8a5a043a168c5452c810a8eb6e94da84df08ec5ab42678db655da0ddd653293d066e115819a81f35b1486440a1812604344e180a1142d02ee1d683a90b9d028614a866f1659024e06a80170752024c05081bb01f209bc5478c6705ee0c3c89e80bb0cde53ba05dc0a101aa06ec07c826f01262a3c17b830f0742099c97c82a30ef6269405d8960854703540dd80f901422a3c049826f05ee0c3c89e87cd1359099e05080d5037603e4547809315a103e6050809305a20bdc187853d04ce0a4c89e80f906de3732133c2d10142024c17b826707520f3c5b085ad1796077c047841b2796282c4b68609054632ca17bc2d104ce005c1d49413079d0b460ef8a1b0142024c1b8839d03be286c0508305132a0cc496589aa85470044a25426793a206ec050809301aa312c6338f0a83770284188809303be0e741b8836b2512266c19889b082a326444a38939032624d205dc20712ed02d60de81bf12f502862ca80d5021a024c4e0877b137214f408680d513821dec4dc80a1130e0bdc15181df138a13b427889b7124e36ec05d810d13821b4c06a8dd503be27141d683ab0e26438497c97050c7e193c784875f06ca0704168889526de119c4dd86cb136902860ef810d138a03541d683ab251227043bd89b9014202d48708d66816b04340499289138203543bd89b901420fac1ef86cf02a1028608681df138a02844da89c10f9643e2050c3ab014e13040504093821a02d40dd8093137226fc13382cd862e26cc2ef86f884cf26fc477826708e626d2133c77f1365024e0ef810d0376271405a87cb136e024c47389b502de099a049c1bb021a02d447389b503be27143e589b7011e0fac1ef801b121a134c25682cd2512429c4c380af0b5a015c0498e2900ce004476e42cd936a099e23488ee837702d40ef81bb05ba0dc41b586b113621b0c198899a837706ec05a83110735098e1d586c1088d06ee00b81bb08aa37ac14782cc8377077c0dd8a1b071602d4188826314762ba2131c1bb016a0fb41ef83e50752))) (q (ReplayFast.packedGroup 6 0x17942ee93d9088655243d98ccd0ea246e2253c0bb038a0284186820506da02cc1f683df002e18cc31c85dd008e0d9c12242cf87be02cc1f682cf035618e402c80a119650b3e05981bd094e0fb41ef863301420b3a2e8c6db0dba1ed2167c2cf0acb0f7c02c8cb2894f446c05d43c385e60b3e0d482ce843b28540e0ca0d0b5e281205dc0b3142e02cc05d8a1b016602ec1f283ed0cc212942b282a5094e098c1ef863305921db405086fd12fa283450281c10c8608742a08fb11fc223742aa83c2894f0fb41f28661143625f40508a0d0c86129a2b2c0bb059202cc2b287b48b9f01b47974565817602cc3d980a10aca0dac18685ce8acb0c342b2839889e33cbc0328e6c854b176c15240bb81760ddc00d83eb06fa040a05dc0b307da0f9405d865f03920eb41d485a70ba2274205dc0bb01660284278825b094d13c6059897c89db01ac0338e3c894f0f7c2768fc700d6019c02f8f511d2e129c49744ed87be01bc036805f00d23cbc4978e6d094f058c02b44a5875a0ea44ef40bb816626fc25280b304c602ec050805f094e056447c804313a1129e15786dd07ca005c1f683ad0752096c797865f0392169c2e89397125112960598263017602841d48971094e3c8c0a9815d09e21292253c9710166098c05d81bd0126028427684a689e32484278897689db25cc352879509da25fc4ba846f008623b2352c0b307521ef42f283ce894f0eac1d484a51e52114422d8974894b05640a988ed295e2482131c97d04ee26fa05dc0b3037a024c05083ab0752129405d85010a6214cc22d82631b3e01a473391e12e56120c352426387520f7c25340bb814202cc1f281bd0126129436e83ed07be0ea43de80bb0cbe098c253c0691b623982131c0b301261ef405d8a0d01420fb41ef86a9054a18cc13185891dde552c7f0426387be0ea40348e6922f242fcadc826313c6129c4fd46a9855e179453a44a581260fb41f284a50f7a02ec32f8fc704b625f2252c3a91f6a00bc7d3809307561404298853308b63f047df84512e421294352c97500be386a0deca17016706f405989d48d4325dc02f892a8b8f35f42e3847508e627f22e3c8f70b8e23ea0efc6a111ea077c47946a18d42077c23689dc8d4327ac23989d885f31a8417c89eb08ee27c2350c8f711f611ac47a463d87d60eac1f283a908b6117c06684fa8bc307149ec446387560ea406684628b9f0fac00d8103026604022dfc3eb07ca050c27d44698d6e1aac4cb42f988de11b44fe41df88d2119447b40b381660ea41e781df03ae028439d85bf0c7e190c17c45bf802e011c0ef85bf01420eb41d49121016626cc3a383ed07be0f9418985cf0bc219944b98fc700be01b403489291e5e29dc73645e18626568419e898903520d044ad45cf84fa09dc4ad89732b4206a482645bfa23606f400b80a10166077c3a3830d008e0eb41d4912103ae0fb41f286650cfe178484180930f5a1bf43b682390e76274c4b981c10c86087446e889326de27342df85770b9d17860de830d05c616fe0508017008e0fac00d839917b6059c07e436787be2f6c02b421d8c860d9a0efc0b30752077c1e789d683bf02cc1d483cf01261e643c98017008e0ea44e989cb08e2271ca5c8dd0837b02ccaba415b837a05640ad89b8837b23bc0ae88f6816702cc10e80930ce6077c2f1830d014206f40498673002e16fc838824e8b7f0dac1cc83df002e460a10ec5e313a9077e2f189d503be19cc10e85e30142091c0d4899f066226220efc0b30126077c8868a20843b02848ba85e3037b0f7c02c8017196641c410e895a816702cc93280a104ee06f21acca1d17ce28220dec10d0cda178c17c40b3816649940fd810d0cda19cc3b685d70bc2178c2d680a113aa274c4e681bd05fa1bac466883506b201b42b8cfa70abe3f121acc2fd0a720d641aa91b112e514e617e83891066231c37586ab0d5a2822141d103071102ce2f189b3050607ec086866d0ce61db42f085e30142274c2f081bd0b5a0bf437588cd106a178c05982f984ca25ca141c1fb021a19b43b685d70bc216b40508a1d14120bf435686eb119a20d40598265130102ce13b835900da3dba050c0a105060a540868679014207d414180a1052a043433b867107be0a4402c80b310a6448c8e9802b1d5e311cab58eac821b043404989c28593024c0ef8a2081670f7c05082830522016400b8295075a0ea489081d72aea011c05982c924aa19dc56442c981660fb41ef863b1c320b243af80d481670fb41ef80b30c760b2408682cc85932734b7386710e76474c6f4428385920ea41d680a1050616b488f83ed07be0f9450682f9142a0a943198a050aaa15640fa8f8723a6162472c8fa31ae60162152c3ed07be0eb405986bf03560a9217cca1707520eb405082830b5a447c50683ed07be16bc50281f505f10b261d483ad01420a0c2d6911f07da0f7c0fa8a17141a0b2450a85af140a0be61d1857f0c721b3414782cf932a0cf44df42c981420a0c2d68a1703ea006c05989d1008618f4167828f197626fc1648b28859f0fb41ef86330a72285a152c6390af10a0e050820107da0f7c15286330142075c1d683e50752447c17c8215051e0a0c32f8571201a0b3c82790ab10a600ac12d8183259e26044b88815067a5b422b8c0a105f20a9450b8a05050625f41d483ad223e) (q (ReplayFast.packedGroup 6 0x1141878b3d15ce39ec1b780c11525079688e893e83c71dd44a6894b23be10720b2c471129904ce5918246821b024c06a87a70f52036e3d189fb08e2285205ad3b91a6601a46e440b3861a3dfa050c27f02ba3c9a049c0b3002e012404983a920ea024c059801700920ea45e580b50166005c022941f13e2253406d8165021a024c00e83ab140e16c4050818b036a22f409989e503c2119440289fd111e235c3d8879927c6270450f84512869028606d8541016602d44a685b102ca1acc00b8045283e27c436b8093009204340f180a103ca09ec0c7824712d109ee1d48f7703c23db46ce880f089e1c6c34441e5816602d44a68093002e012408681e3008a028413d827504fe25a44bf89c105c2093a099c0b3014209d413f897f13820db41678bd881b702d404980b3002e0124086833303c6028400e8949141e1eb417985df137a280ca16827f026606d452640b5812602cc00b8049021a0ccc022941f02ca1db435580b501b60b240f282dc86670ea42e483ce83cb0c040df85b3144a079216ec9f908d627b2164c0b50166005c022941f0591036e05a80b3002e0114a0f80db0593250c235894483c70ea433983ce81b709fc18080b502ca1aac086876d0166005c02280490126028416483330b5a17242ea945b1196202c13d827501b627e44fb836326ee06441b6818b158e263a06dc10d0eda059435583330b5a516c465880b0166005c02480930baa172433980b5008a0b2418080a104ea0b740df81e303160d6417080db0492258a06dc18b021a024c3cd86e302ca1db4050819101b6092c4aa43598316091c4a942dd82ca043416e897a859302d40598017008a507c62b429388d626da05ac1650d5602cc00b8045283e04343b6804901260ea43d8879917960f3c2d6866d0b9202d4149830128b6232c405827f136e26ec4de93770322261c2b1846713690a4e05980a1127a09dc1328936816b0594086876d016602d449e895106ba14e40ab81531206247419580ed127502d60b286ab021a1db4050830128b6232c40580b503c90596086876d0166005c02480930752253c0b287ab0f6228744e183cf17960c0413f85ad0b9217641ac41658166005c02283ab13fe0594070941f13e611ac2328a1d2186279a0b2c9ff0166043400b8045012605943c98a1d283e11ac4f9416593fe05944e1815d0166253c13f80a107d60f9451082930c7a13d479441658166005c02280a1061e05941cc836d06de436c4c041658166005c0b28044821b02cc00b80450142043418782c886c725dc3d8897085bb1db404980a107be19444de89650f361eb45098a0f0d56516c46288d7095a24b416e8363135203b46de42dd89ae136c23189ec8527135c26f84db1266118c4f940db848e25844b4896d28ba231446b84ad01b6247a099c1331496379a099c5590abe3f7206dc36f00360c1486f82c3073204cc36780db0155024e04980b30756005c02288bd0166005c149941f00890a4ead380b3012650b415582dd021a17441d683ab0d861a9c3b6829307da0fac4a589ef13c611944fd87950b690d9e23389ee85bb024c05982cf05b90b268a382c885bb024c18280a107320b9401e8366859f005c02280df00790a4e059894b012602cc05d830501420fb41ef827b04ea259c4be931106da0e6431983df1b62092a049c0b301420fb41f280930176285c4ca8331059e09d44d5829312f90b3e059894a85270dac965826117420992049c0b30142005c049894f12720a4c1a483310ac90a4e059829301270b3c0498a14816b099405a40938666028416782dd0126285c23485ad28b6232c40583010166005c0f285c3037e28322ecc8cb1422202c5ea40938eda3754547809305920dc43e589f30bb211bc47e45d982e642022b2c90312760dac5ed8044894f009495042dd816602841f683df003a18cc0da82dc85270a4c4a743c392fe017c498436781663dfa199c0b316590b3e05982cf05e71afc00b8049008a17642c142cf816602841f683df003a18cc0da82cf05bb0b7412782f302a23dda16ec0a1016600740da83ed07be18ccaa342cf816600740da83ed07be18cc0508247016600740da83ed07be18cc02c82f302a23e3c03a8e5884070fb400b83e500360ea45d08b990cb502ee4a5827f137d02ce05080bb038a1ae405941bda23e0702059c4a7037a02cc1018565068226fa152c5ad1bdd080e10182cf037a02cc0d583c284070b7425382cf0c0a06f405d81c5016602841f683ad002e0ccc12782f314b20a941d185dd0d16080c023836706da41bc1cc4367875a0fb4302824f05e6296434580930f6a0d9c1bd906e86cf18141278565046208dc5244333859e1814050956685c30db41b342dd894e0b3c30281bd0176071405980a1075a0ab41698693040a1604179824f06660f7c02b82dd05a60b841d5801707520e641b38171008e117c2f282f88bb7019c69f44a7859e02cc25383ed075a0bcc0d686cd14b1129e167860501420f7c0d495492626093a167c0b307da0f7c16786330c72129c1839310894f0f7c05983ed059e06f404984a70c660a943da92cb066515964ac833d12a90b3e16780a1048e1592199c3331b81129e16781bd012602ec0e280b301420fb41ef83ad0756005c1f2830d06da08142538e031966015c02c83670732011c8bc90bf02e2) (ReplayFast.packedGroup 6 0x36a103c09321f601cc06a8093075a005c18682070c3e15e42eb85d50091081e11c807301aa024c10380b51645081e03980d5061a023c4ac807105c2024c00e8c5b133a22fc0d981b7040e2d144b896f9038a0982186c08f12b2024c00e86c50d921ccc4dd8987036e2214656819305eb08c47254073811e024c00e876d00e60f4c38390f5014244146629115036e09fc4dd8959130e25c40c98271044a392a13fc27f0f020b364cb833912d109fe4b08339131d02869a089be80e71db404780930d7a01cc88987f5215101ce049876d011e01cc05d827f220a0282039c0930d7a0abc82e80728143023c529893c80e7024c35e808f05e61db400b8073061a0112039c6bd075a0eac15786a70e1a1db439e8455220a50ac6f183391b42255a038c08f01260e74038876d00e608e482e83d3014244fc0ad40a181261db4039808f047241741e9845522260b348d485d305ea146405042f5812627dc13f82f488ab444c00e910526e90bd678781912856263a13fc27704fe1a8c49b42cd8126444c047801704370b340224073811e024c039905d215101ce1578d271b1a37dc1c3852080e30354039809300e208e43cf8455043643ec4b4407180e60354231807105ea12b425444df84fa259a256c0710126057410d89668953023c4df4071855e349c03842f5811e03547c682f50125118e04989fd0f3e27ea039c2e1073a0d3c06a84631b1a023c371809320ba1eec25483ad0756086c25684df12ae1c3403986a689bf04bc0498da1168a029c26dc8eb08eb11d44ae44ad873a0d3c06a84631b1a023c371809320ba43ec3dd44a981260354047821b21f6256210dc21b1b0638dc591823b1e59086e10d8d2b164611a61188b0e869f1b8c047809307a60d3c82e878116c5118e04982e1011e056c16e86e306b1117e19289a488ab023c4e0815d13f9111e2e383599afa507c1ac439d81261b2435e86c705c2006c09780ad1afa507c1ac836393fa11944f8435988e247721a7c08f01260f4c82e823913f50cce35685af0dd50c36047809301aa0c341e98b6320b90c3689f809285e71b6c36e83d2811f023c170c09307d6006c9c942cf8d7a4172164cd9113d1080e04981e387561a6a086c90f012502ce1d59280811f024c1d5801b059e078c136810d0082023c2628455040637141999367278e2c9c056408f83c609b4086804101660b3c049808f002e277426482dd0e8237141999143073904360598093011e0eac08641e381660b3c049808f07560e7c086c7a905922772059c2cf0126023c08680b303c60e7a059c0b3021a023c04981e38f4e078a059c093059e0b841368041061a0ccc17980b307390cce1f683eb07be0eb41f282e706d60dbc93f9464861b0434049808f06660c341c683710e8213244f4433385e602ca186c10d059e024c04783ab073a1e4416489e8821b024c1d582c90126023c186810d01a90c3604780930f4e278a179c501059e024c04782dd05e60fac00d866318c64f1a16ec0a305b90bd6591824a85c3024c1d582f5216e2c9c17041e394361e440f142e18a020b3c049808f05c10bd628082cf011e024c16e82e185c20bce3d18d7c85c3023c5b089e2859f0b3c04942dd8d8e036a167c16d02e20eaca2785c705931b1c264844083c7278c50d870718d104363ba944f13c9036e1d584c9088d023e08681d7002e023c04980db02cf2d1402240db8126023c8848431003602ac048c0dd0079023e0f1810d0862024c1ef801b01b6015c53780af0122059c1678c5d0f4e023c21d81d7003a0b22167c1670862006c06d80af07be015c32c42c9a20a06c40c68905044a394a0b3c16703c6024408681d70756005c1d48049008a037c8a2845f23ba27f20b3c09301221e9c21880db03c629bc08681d707d60eac00b83e5075201140b380df08be13dc8ad40918862006c06d80af03c629bc1ef8057122a02444fd84a91c5201a477a40db83c6024c06d82cf00360b2416e830f02da198c1ce8b6106d62c2216ec10d03ae3dfa164c10d03ae005c022830f02da198c164839c859f024c0f182cf01b71e9c06d42cf803610c4056816d061e0fac6f642c986da25f402f892e83c710c404983eb00361ea40f18171040647946f641e38862024c00d82c92212078c05582e500790b2608681d70862005c00d80af008a024c3d4830f02e630da0c6c1d7003a06c41d681510d8a160430f8995031a259a101c0930f5205c426284551b8a04ba0f2c2f5104607820f1d1090f52006c9b3909b02e602aa0e0c3ad075638441a786df02c61b14872416588ea23fc233941f13e9058e1d683a90406168a086c3ed075a0f941d4810d0eda05940f1816303820a2432f8201223d07067a0919482c7024c20d84a5059e17844be82c908621db40f282cf0dc60f7c0b18057226e0e7c0b685c682c71294049816312ce092c31681c1048a07ec7ef806f206d058e1388e6d09e2533c02f8051040e24940b1890a859f024c147828912ce533c4be820713550b2650d8643141909ee112821f1cb50796049944f1429078e086816500360fac14a876d061a39ba0b2c093075a0eac0f189510dba1c1c0f28945129608e435386bd02c907960f1895106e204343b68017008a05cc9e341e3929604343b6809303c625140f2894d0e8e09ec0b9847511d109ee04980170036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2860388093075a0eac06a87350e5e028426086a7015a132436d86e101b6043419d898d08d6265a086c91708d6244206dc98f0676244a056c0d5015a1b6c370835906c635f2056c0ad01b61b84a5f40db812601c43978735075a0eac26086a6815b028403880930e6a0eac00d84c91325028604980710e5e1cd41d683ab05561a9c37082db0db6508417c83eb07be2d1483c407181260f7c038805701420aac3648b4520ba077a050c09307be01c402c808f015a04344e286dd02a2036c0ab92f50c4e028406a8b230eaa0abc0b3c26504c5055e04780ad01260f7c0388057021a27140a889c10e0e064a06dc3ab0752116c04780ad07be01c40498057021a2714383815701b626e20abc08f015a024c1ef8071245e01620a8c7070d7a49c2086c747011e02b44dc863d136e043423589c0821b023c04983df00e2016463789be81b7024c0478bef02a102b604983df00e2016402b80ad131e055c06a810d01b631bc4fe816703272fbc2234167815a024c17a898e81b7117c0ab80d5021a024c047870d01b6468a0abc09307be01c402c876d220a27ea056c09307be01c402c80ad0eda1de43c09105143650dc50a40ad8126035408680ad0e0e1e343a1820701b60c9404983df00e2015c06a810d0e0e2fbc3c584471359036e049878d011e0ddc6fd40ad8126077c06a810d01b602b2086c09307be01c402c86270982043206dc0930e1a5b4c04983df00e2016402b8c6f01b6059c93440db81261c3416e40ad81260f7c03880570e861af40568997064a26b4076927d078502b604986bd07be01c40b3805680e301c404980db015a055c35e828303260352141c1d7011e024c3b683d3198a441414b4157815a036c11c8071012641740c98157011e035437883d2832719e418a40ad81b608e4038808f0126005c1d480ad20ba057449e91a901aa19e4a77415d8472024c82e808f075a0ea4148828b222644841e98bf701aa19dc33c857903ea05744b1896912a625944b685af0c86159c827415d97ee2a2c8e98a331416280c4bc86431d5e3acc2b48e5a815b036c038808f01260eb400e83a90d8a1af436480ad137624f44c38291224225640db89bd03263ecc429867902af19d43a040ad81261b2435e86c702ae02b44c58471132d02b600b828302ba011406d8071002e024c36486c7003602b43458239011e04bc90181ef240a05f20aec0930d8e006c3648283015a055c0ae86bd0d8a036c038808f003a0a1c0bf8291036e0b343c080d50cee19644458d5e850f0cec481428382ae024c35e86c701b601c4141894d08e22502141c0930d921af4363829106b20b320adc33912ad055e047809313720a1c141815b02ae244c0768b45134a263c047832513710a0e06d807101260a0c4c782e10d8e1af496242e1811e26e411c8093075a0eac82e8a0106ba0b8435382f58e1a117a141c0db047201c404780930d92417414186770cea035445b83d28507036c04986c9011e26e4038874104724174500835d04da0eb41d4876d0ce219e43cf85790b4627f44fb828313f10b864dc826d075a1b7c36d82f313f227f406a82fd0cee19e41c48579106627dc4638332850f024c8b3927d0d4105464db84651369036e04789bf00e20a1c1368041059e0354047810d0126468c38680db02a20b7631e890f134611944d0415180e20a1c1368041059e0354047810d0126468c38680db0f761af4194832502a224520efc63d121e077a06dc09304da010416780d5011e1eec35e89b9134a0c944c7832912262d1406d863d03bd0a1e049807104da010416780d5021a1c1c59a82dd050e278a16ec09300e209b4020905d0d920b3c06a810d0e0e2cd41f583e5003619f416e84f705c204bca0f80ac85c30fac1f284f7011e507c0be42dd8cfa01c41368041059e0354049808f1f1a04343838b3505ba05f49658d5885bb024c136804120ba1b2404783eb003604bca3280ad27da03941bb905324e90a1e049807104da010482e86c9059e03540478f8d021a1c1c59a837d05ba0b841368041002e0a1c0b09382850f0a1c09742dd85ba024c038826d0082417436482cf01aa04343838b350f16006c27982f501da050c09780ad06b249ea17ac01b015e0bd40a18c5c85eb245c233891085bb024c038826d00820b3c06a808f021a1c1c59a878b1372270423889b4859f023c04990a9059e0282086c08f01263e345914071811e043403889be80e7023c049826324fa26aa038c08f00e603540868f8d012601c42608b22840f024c364899482a326545a280db11f211cc4f140718496023c03980d5021a01c4170809309be0abc0a886c920ba1eec08d8ac482a304344b383391329043603980d500e20b8404983ad07521e7c3c68207061a04348908151059a059c48785c682cf0b741ac4151829e023c04986c9168a300406d817d035a03b40b3815105ea26b44d389a905070bf4141833285eb0c9c6c9847512d1059e1ae83571361054613e84db12d1043604982e1002e059c1868093075a00740d8810d02a21b141ce410d85c201c4039830d021a00740d880d501261e343cf808f0756118c2df873308aa03b40be9057095a32b417a8884895b25a44ae846712bd118e03980d50126005c1d4845518b619cca77445585c201c400b8d5900890e7630f8580861b43ec04940db814e) (ReplayFast.packedGroup 6 0x15c082802b2d723aec21d9277056e0e8442088392122200440c88450ab2154c0ca922109aa0bfc0df8593055743645ea42a995d60a9e27e886528150a9603e923085270654143c5b109a905560aa923085071d54ae04193856e009c0c18227074e217c42e87fd261e064c4228195090e12142ae827f91221352139c4830a0a12ca131cf370fe23ce210ec02b16d1086e21a85171ee9081e42f88132115080e21693ea83cb548cb6441e390ea077e3f5800283a7120c2828f74839b3cb485e8f0e8393087cb6441c5891e4d320e0c11923d106f6394860f230e56fa0c9c5f1030645043fe88130c225b340cc418d822e10ec5504167854e0aa43df41658392171487741638d9e43f2065c6cb239d027600b808525aa03f497b814d167e030406592a7058a02a204bc0971f5210e476e4097886a10dc76c4003813a000c04b415d87e6547a0adc49528f9056600b92f92db643b20abc307035a53320a8d0b927b104ce033806500d23c92086ce3d01b701bc71b40d5802e07340e9801e8177005c1bd90ea81674e7c8778b46815b0084af540a1874e120c9004093838a197a047c2d9237501ce16d82e7073501c629185191f11007698c90bb2a29006e1b484e32879005e00d8071003a024c88e80172976011a00ec0a1011e274c0508073003a03543bb80ad02ca27a2056c0a1011e006c11c801d00e2024c82e8cbd138e119c4e4408f80e2006c00e809307520f3c00b9413167a507c03980d5011e02b405986530eee245c194833f135a4a2c0d740b380e2006c00e809307520f3c00b9413167a01cc06a80bb0eee0592056c0ad00be02ca05dc2bb122d02ce049801b04724174364807120ca00741d483cf002e504c59e807312020cec49140ad8126006c11c905d0d923314038801d07520f3c00b9413167a01cc4b7833b1211023e038801b003a024c1d483cf002e504c59e807301aa27943bb82c880e7023c00d807104e627040498017015a504ca0f89b708ce01ca056d575011e26ca039c1e31369006e04789bf012601cc0568a15016616b400e80d5011e005c00d83a90eee286c82e82d305be01045cc826d0176137c849821c816716b41d683a90d261b140de81c0815b01cc2d6801d00e2024c00b94bb1aee011a039c08f137e01c400e80d500e628543bb8a1b0142278c3e583668143080c038407380e6265400e8071011e024c47394bb13c623e40508a0513a242bc05d894b03220792050c09300e252ec47c801d11ce278c35e86db00e6265404783ad075643c405d894b00820794353818b031a18b45fd4073803a0354038808f01260aac364905d137e286c3bb962d1429007604980710f4a1e8400e810d0d92054405680a100e60bf43b6813306ba02cc1c480db02ad05462c283ad0b5a383c10e81ad0afd02ce41988c7014201cc17e809300e21e943b686eb0d5e02ca056c10d0142024c03887a5011e02b2099c07101261e3c3d28a1a821b01c4049878f0f4a286c04980710f4a0434047826d07ca0fb43c7801d0b0a196c0b3410d821a0544099415786be26aa0a8c0a106ba01cc17e807101261e943b683a913560d7c1c48833118e0a94676413380e2024c3d28994821b028403880930f4a0c944ca407380e2024c3d087a51429007603880930f421e9450a80a100e2024c3c787a50eda0eb41d48a0d1436058c1ae85ad021a265467688c511ae04cc00e82ad05be26ac2d5870528ad007604980710f4a26543c786df01420fb41d683ab07ca1a9c362833912ce0c944d5807324fa1984252801c8267028403880930f4a2c92086c09300e21e943c781630b5a028450d835d0dbe0bf43b6808f075a0eac1d482ab0d921a9c37d870d0e5e26ac08688c5119a235c41a874d01b618fc68a8262821b1bac35790ad13c5036e1c4832902b224545a288f8803b00740da86df00e2024c3d2808f053e0abc09940ad8176558426f40a1811e024c03887a5137d01c60478093014202b406a80db0f3e270404780a1015a035404980710e5e1cd44dc83ad075608e435386e1052502b604780a10126036c11c80ad07a6270482e86c7088d02b604986bd0159036e05084a8815b023c050834f13821db40568093002e31ac8549113043502b60508071011e024c1f683df075a0f9439b873901aa0d3c17989c124fe37f411c8041189e02ea050c071011e024c1f683eb07be0eb41d583e501421db41798383008249fc0568057099a1b1c82e86a707a61c349448a65021a092a056c071024a0eb41f68071011e028417983e507be024c1c1804124fe0b3c3b6801d015a036c0a88dbf07a61c1c87b943a82a3024c00e8017222638540da8b45282622da06dc0ad075a0fb4038808f01420bcc1f283df01260e0c020927f0eda0eac12780db04fe368c35e8c6b0d4e378c386815a815b0eb41f68071011e028417983e507be024c1c1804124fe0b3c3b680ad01b604341e9815105220b346d192cb0f0226920a8c093198a023caf4410d875a0fb4038808f01420bcc1f283df01260e141c1804124fe0b3c1d586bd18d61a9c6f1870d064a467417040dba85636fa056c3ad07da01c404780a105e60f941ef80930706010493f82cf0eda00740568dcb20ba122c1e940ad875a0fb4038808f01420bcc1f283df01260e0c020927f059e1db400e8291222605746df86c5036d)) (q (ReplayFast.packedGroup 6 0x54e40da8e41158a55721a7c815103221243f0938d274a45bc720433383ea34ac693829f071a0e4c8fb923103da226c06080dd106e3874a9c8e40865334ac14d82a104be09741c9889b24622b7c0628837175e1144720431587fa0be6390860f09fa531a170c2270be219c43378e491c8647bc84e80050052227427e8e1d213e219410884192bca147471f40c39c7259f471a4007821a38e41fe8d271c8e17bcab48e3503ea0be41708315042a096c00385852d0239240618285055238fc194820f260e579400281812a7615340da8ac50bcd0ca62f78819213e204c432889d1156106430786490a02583218fc89f15d5030e00b81f51a560a7c1c6839323ee48c4869889b01ba030c70e8181297a2044983431583ea391c6958d2705360a841b696811c920e4c91882fd84d60ba401e93ee85f3461472142e18cf25a0472442df83ae2ae2164cf631eb902ce0aa82df00d202ca0cbc22529f102ce00b819702aa39140598e1d00520b2411f82f91c8e0b841f98d5524d639242a683b3107a218468f82fc85c30b240aa80b305f2391c33581f5047e38740978c5d1c7e49dc41c884509aa16141708e43159e2b140d883cf20f90b8611f857305c10be601782f9287e3784721430d84b617dc63642f983ea08fc70e812f1c7e49dc9f288391b9e211433b940d1c86127c170d2db250e071e9a8939281670554164823f03ea071c1f9943f1c860b843358b7b05420a6c20e825d079e02ca170c155038e50fc721823f1c8e5ab4a06858910922184a808db90cee0f3c66141c782aa07d411f8d2b1a4e38fc0e3866b05420a6c12f92c9079e02460fa823f0ae65b84a8580912461071e1fe8e4705a6071ca06884910c2502a169c1f5047e19d42b9933b05361cac83b419782aa0b7c0cb815500d2391416980171c3a0be417094bc85fb5b6c72042f99c6a387472394bd05eb210440c82f3843e4882169ce351c3a0adc62e8e3f087649dc1d08839108a4e2c62e812f1c6a387415b8443150a11bca158ab2857308d4af7420ba7e22ef20cbc15505be01a416982c902aa391471a802b032e085410582b91c8d0b8641c88452db64e3472042b9856a39049c688471076564c0ae42b5802e5b6a105c183005e0ff497481bf826245f20cbc155005e00ac1f98d251a520e9c1708e470cd649b42a683b3108220e44008819108a13549c5821f0306065c84887bf03ae06fc15a82b90172108414d825104160c7c3e342e1802e0554017802b07e634ac69392611c86080433a829b2cda09442a6859f076620e441e87db108a21849d2938b271a5404098844b1c8236e494a852d09ed0b4e0aa82d305bf449471c42d380d20b4a16ec559046a129a169c1551c6a38fc01583fd059b10d46d7940a8593055406d42ad8ab2538a06dc06901b505560aa8f33055a4bd47a382c91e2642ac929823d07ea04147a282cd02423afa164c155055a4bd4b3e8f468577427c422924104c7561426a4193818a14fc27b4155a36e0aec15683a71a4e064c0fa90ab24a608f41ee83e107c6041409082c91b163cdc75e8729044e17c41698611113a228c27e87db108a425c13184d50b0a10dc6b084b71b5214040aa939b04b63cfa169cebd03ea15340dc91c922e22d14a2f843717510b2608283a708060b2439482270be20b4c308889d11421f9c41e83af094606f2169c1f50a9a06e48e49171168a517cafa8ba8859b10ec0149277107e1fb486b854d0c150b260fa818b074e100c1368ec3044e17c401491ef2bea110ca5e8b05108220e441f81e109fa21143f387ed100e4e2c9c6841f21ae21442a686ff0c21064e15d82ad25ea0b2479b8f11043e1ca41668ebd04fe064c0f2c5f1043e079213fd221232655e20c9cf110aa215748998ebd0be23cdc3948d85074e100c0c984430a4a53fcb808da91e7e080408b87291b0a36242438485090622a479c88db086e12dc3a588710eaa2d54422827e859b0484169931285930aec164967d059a041408b80571d720b4e1f092f725aa0c8c34f868d0882472c9759518859b0b24b3e8729059a3ae493b8841059f13f457542cd82424c4c04283e12726040497b8323215a10d455a42c9acfa3c5a15dd1b7055a4bd479e82ad25ea3d646cd83a71a4e0aec0fa90ab24a608f41ee83e107c604140908ec9087649dc41c883f0fb6211484b84d5271635842c2844b1ed205547b3825b25c650349d28f611eca04c427f939b0f3a23420aac6710cbe196c150910f04ba4b2c1c9815511350aee15692f51b2e00bc1d384031e3a00ac10f81830576015c1ee83e107c60b24764843b24ee045c15b8841107220fc8488801103221143df90970ac23c6c0ca922109aa4e2c03d84211ac23d9c2c2810111223da4336910f0df60c8a164d2f5005e021486292f725aa04c418d92cb06464ba4836869d1ece094433086650cde03542d342bb8306087c0158d97005e0e9c08281211d9249dc15b8841107242444008819108a1efc2b08195244213549c584211122121c10d42ad855a01bc79142ad80de3c8415691b705750b1641c94bc85772e6c0378f210e520aec75d843b24ee045c41f909718b212da15dcf211a4e005c6c1967d1e1e0484989808500aa0f84905809d25aa4d1c97b8149064647dc90e90e6855b01bc79681cd055a46dc5cd42ad80de060c1fb8059042a) (q (ReplayFast.packedGroup 6 0x576b8394bc82b3019c728403182b24bd40ae815905e200c479a820980d63e9a018c3f700b2085402b8105005e102433385ad0bf600ac8db812105c20aec15b83531b86371c7df8f251f82060c09b848325b248cc2f0887910ea1f74400882d0062018c0ca8209172e0d321a9c3f700ae0414017806b1e925c8453942f19ede01ac78a42bb9db601ac760415da70a0566017866702b2057417883531ca238f47478e730056087c08884350ca65c841d883d91d2220e441f82bb212e1d545ca8e9886a716b446f42f185e239cc0ae815906a61546042811b0cce0804070921723f229fa1a9c2f102ba056401786670b5a0e9c10091f91fe23de4772869d044a4ab45be93870f9e01ec7f98845082a126c0a1938b23b2112c2a842f182ba05641a98e511d1e154c046802b1a86053c1368041005e102433385ad074e080490f80e100f247e491888390fca0bc40c188450fe620243df938b077a02e45ea80d91451154e7288e27056e045c0158d3d1a82053c136802f0cce0e9c100807923f21f94b9094bd0306087c8488e9110721efc2a985610936050c03d807f10621bec8ec4353955a05620aec15d06a610965c68e7286a705740ac802f0b5a0d4c0088e511c7a0ad410f81831d2204dc9c69491108e0f6496b881322d50d4e0ae815907e616b42fd8659002238f4170958282bb05643338353025205747398f791bb208d410080e10c12454c14f81750026060c1288131268a0c6c836415d82b20d4c2d680111a863944015815d09923a420aec667271a211c0ae965b107610c42a683b486a70d4c73983f30bf60ca41db8f791fe63b9415b811308a2125408f93f30ca21184543435387e60ccc0ac8aad1ca2389c15b8e910cce0edc2288495023e19449f98461185905661318425267e1094b9481590d46232431b8e6317ca394474c94bd022e0e0c1a98840884b0564b94842501c2046c04293e70bca02a4098830502fe140431b8be514c23a4231bc0670d4a580c7df4425ae52056401786a3084a2f9474881172e4115ae08b83830e46465c4178154884b019c3528fbf270e3f020acc15904c713b473180651e4905661f986670bf60ad40ac812901c2125480f80850bca0434054830521aa12fc12294b682b35ca4351802907e64ec405a802f0812199c1db85fb092a047c95293f308c2091431b86390a9a1b142b587310d4e022c2178425271e10c40ac8131076a20e43ed884504c6018a352c067046a3dba351ce2700ce3b6a350c41509364c8c96594668d3b04640088ff08d371254082950f2cb64b5c97b94cb06451a4e83791ea8d131d443d9467d8056194e21a91be8ca30fcc16586cf0e72134a02dc12507e6016a31ed08f03350bb624a818b07e617ec333856d0ae618cc17686198e721cc4b1a93928c07033c2304311ac624a3a176c6df05da0b9c36d8da706222afa2f2c08502364a6a2f0c43b10e620ec909854d1b2a1c6408b84b489bb120c7ba84dd271517762838e988bb318240ba45d3ade64e322e8d2cb2645171e2a68b33076600ac42945c58e0e1e3c39f45c3810a007a2dfc65f221e09822dac3812b223c922d1d023022e3bda2cfc2191f7d166e87e91808b2703847be40f9847e07d407c94ef05b64aa22bfc1132685159e12f825d113637ec96b4565844e36ca2b1c4350aaa0eba220c5fb0cd2196a0a2d4e9072e3e340e288372aba051437796392992166c220455d847e19ac2fd80f903ea1a2c34a8ccd265e1cfca5b45518eb613fa2a0c505203914e6b14829a8a4b148c75145218bfa55ea27ad5331c5513ce2fb88e481ab03545cc44f18dd21b9483f44df823e129226dd369265d13363c08c10899304a4304871489870c6c95d44c1818e0532256d14110e61ca4a9481171afd12a624a924a894b4964297814326e2032496584f889470474929449f8116040a143c2b7004e217c42e87fd108a0654143967483ab0754ade449991923f5a245c5f10446419a23ac589061911c67e790bd1ee111ae29883ed072e19c453144658cf24cba231d1c929dd117e07095b523e111561f083dd0ec2051c27f43ed882a0fb2223d0032cfa3e6a220c67120c510b696588e2883b00540198a9103610fc6090808525aa482c97b831b23ee36cc0c0801e87db1264301810c8133001404c43eba2fa387a1f2c5290a263aaa1efc2b707410e061c08385084d0f4e30e8b8287872004b6443b9903647f21d6c30505850eae11b8aa287531b5c36c83b8862b021497b8314873b0adc001438980523b421a9c82d02ab08ac15b872306a5001e0aa800700d238ea1bbc0d32a190c36017830c802f005c6674189802e06221b4c01718a50d9e00b861886c7005c384435f802e130a063c017018d0d7600b90ea86b3005c55d40cf802e033a1abc01715e10d3e00b947a8667005c95b42bf802e0afa01fc017007d069e00b81a68653005c9af4315802e4b4a170c017211904ce00b905e821b005c1f840c3802e414200fc017003d02ce3ae8716800f02cc0038133210a4492003c155016638e41fe83a70be2089c0038e430aaa47bc84e80050052227445084fd1c3a427c3f3883d10ca08441d784192bca128c71f400782aa02cc71c810d000e030c0fa85f1044e0ff417083151c92349c1548e3f06520ccc1288285069e4c1c1078005030257948f68e1d0a9a) (ReplayFast.packedGroup 6 0x16349c58409075200ac01783a702ce087c0c195cd0f7e077421080b90102096418e813520d91a7611a95090ac10b7632c8c5d084a194c2a782dd1f11194e93b8841108620043ec865300ca39442ac81c88ca73c5453d8e3c8c6f01ac7df461980ca3c5226ec07f076e0a4e0368006832f0ac4143407f80fe42f40cb8619276202d415284dd00fe42f430c9729052628ac35144dd8526137403f90bd032e1864731825300625ca41f983b7023e12549528e990706389c10c84a9002653bc0eb82812a62207226ec07f217a065c30c93b1016a0a920cbc07f217a1574b9484dd00fe157414980671f7e42f40cb863689bb01fc2ae8293217a398cb948be509ba18de05286a289bb01fc85e8253087649dc0148117108220e443e87db108a4e949c5813109ba112c74884150666126c464939b09fe3a6428087470f090a4e03482928c470894b01429380de0a4a152c12901c2125404293f325ee482c152429380fe42f4149861907e617ec1708d511ccd186603f8031076e03e40fa8592852701fc85e855d05265ca4b9583fd014a56b465c4179810a482c0bb8179027e0a922bdc43b1da90a4eb94972b07fa0294ad691268337120c08b938082ab0e0c0aa407f8062066c03f80e1076e0f3c02681fd83fa17920ecc0e1023659542f2830503fa05d4a47829e8333142c08b8483086e4e0203fc19b00624bd41db807f033201a401783a703b2045c2bd82931ca60ad42e9cd511ca90a4e0188069005e0e9c1db8027056e188c1498e748af7214c74e8027056e0a4e10f8183050e004c03d94ef0f7e075c2bd4199805e0e9c149811702263a3c7288e931ce60a1c01382b7043e060c2ac807b0f860662149c02f074e3be47678ee51c4e00ac0688119030620e477a87bf00f60a1e1f984a880ff00c41db829325ea01a433581d900fe39340e98e53023e0f3c55341d3805210ec93b883f212e358472e88c903a6395203fd2f500620a4c03f806903b2087c15b869d0ba6060c14345d3a5ea102430c8e7526b639fc46485d31ced186608f8495056a4a9473b8d1f1cfd01fe018806903b200bc1d3863f1a9e214c73c8027056e060c30c8e9d24ee20e442287bf00fe135230cc031076e194a0ecc02f074e387c7168e231a3a3484015821f0306156498f80d103b207744208839103221143df938b084202e404082592af90a4e97a8619052639445158f788527087c97a86190c6e0adc1498e730d3b060c8a64293a5ea186431b81830525194e08f84950ca20f3c5414293856e009c02983650fae1f3c4008845052512a608f84a88c6f3a4c0088ff48c47156415b821f2845186677c8ecf1dca0b74713419ba70a00c40cd972900d20ff41db806f1c9639a40159279107220f44228861271613542c286192e56478420a935b261a109a30cc3b7056a47822f0c6231839066eb9480310336119c731856d9ca253d4749446780ce1a947b78fbf055a3f0a0cdc0312e520edc0cd80e102520f3c026924323ce4a6a0cdc56d1cc639447498e270ab200ac0cd81db0ff620043fe8845108222649c583b508ce16f22b6c0670d4a1a8c7b78fc3022615862ac84a68987060c1b244a58c6a4d4499643bd8eee2b5a1a9ca5f06a3025c55842bb907659920cac02b059900c601885730cce07ec982933d032a00c42b9866703f64cf4982856d057642f403783b700da001cb9480690bf60bb4052972b224e025c08b92770ba620fc73390971192358421342ed87e6047c24a86190c650aee01890bd2e52098c15d82ed014b038490b811b27ce050405242ed84c61a8c5158e6317ca59cc129811724ee174c41c883f1d221f6c422909711920ccc9cd8e990a02596215dd305023e0bb20cac23f1ae24cec14d836d012100c615d92f5057600c41db806d000e01a40ca86671c9a34dc0c1821f06a20384042811b0aa218249f39345244604c418d85e086a3393410f81831a6e1814602802f074e388cb4282b7058a39d4b7e81170ba639dc24d88c9028639fc3918d6110f221c441687bf09860d42162c667040247e41f9811f092a12a49f9801300320d4a0cac2bb006201b403483b7000e00bc2048667032a038490b855127ce1794218965b02620e442a69223075e086e1289134832b0edc00381951c3e52f421c8839107e211484b938d1caa137c4648e531cba045c6b04195876e001c333820123f21814602802f08120e9c31f802b094a18dc0c182c524ee20e442281670f7e0ef403fc07f24ee210440081830056087c15b81172d92065410d8561090e2242162c183005600bc20483a71a8a0b14a5e821f056e01ec03f88411072424440088450ac206541de938d11223a6c37d8cea8c6f00ac01783a71c52060c21a83b1107221143df938b271a01ec2258e2b082a126c0a196a4894b199c10091f9076e0fcc08f8495094a12a49f986510026006488c83531a9a348c5a48451056e10e46104353a40608041a995bc8bc3094483642c580520b122a9cac329790d4eb1c901a858b060c3df82c4857700c41db806d000e4e1415d42ab8556230215dc03100d201bc725972900560edc03680070576388490b933f0862399c1a6cac307610aee018806f00d25ca41db806d000e0aecb958117087649dc41c883f108a425c9c58d61084e23248f042bb80625ca41db806900de17ec1f9832923c2)))) (q (q (ReplayFast.packedGroup 6 0x2b1487e8c730f6a14fa0d3c05901821a7420985fb0cd63334051812f093609b402080af1a961d6c5d086530cc208fc1508827259902be11f866b038e0a640d640a380b2030434e84130bf619ac666826d00820214a3084a5034e01641368041082617ec3358ccd01821a740429461094a194c2a5823f093602bc0d880150c6e028c02242c18c322e142a28c13065a310a057c0850582352c85680ae894b021411f950b09491a76335825f02961a82252d65f0949030602c855d018119f65558a6b06822a5a329c1f3258204ca31ec63d0ca630c419c8c8c8ca70d1c1a08c0e8c7b2e045dc833d172106b62fd866b199a08fc00c8089011606c40db93eb03e607a4b1c8d38818319ac02c863d025e03040d68299847e18d40e3942103e64a1a0d6c23f0aee06b487e82a0838f071c31a40c18c7a04bc20985fb0cd63334136804100b208fc2a581f527de06c414c81b9003215dc94180fd167e53240a68443018214dc37b88ba8c7b104c2fd866b199a09b40208059047e0214a3081f5053218f415e86a48c7b104c02c823f03ea0a6401b85c3010a51842fd866b199a09b4020863d0c6d0a66335825f053118f602c81f50a9609b402084130bf619ac666823f037215dc9418549006e028c8b84637a79a4fb48c8461986fe302c5c24549810a5c7c0574299a6460dc414c41a7ac32069a160c08505820af494192f727264b040d386348593539416445098ab21862210c4270dce3f32178d2cb28720c8a104c523084d074e08b857a839b4a0c95941359d261b9c74c405988421d4c02c81cd026a4bd431b813525ea01640e982f1039a04d408883f7084217ec90484810cfa0822220c0651d1d04d60e9842111b213bc1048059026a156401581cd0d3a3a3c08885090a363f243918e990eaa1084209844100b2074c46c84ef006e194c2a48e268a134c047484209839a016428492f50411142602c81d30849073602c81d31e6a14240e646198c7a484a284c05903a64bd47928f1508422364a7a8f4c839b074c02c8e3d1e923cd421088d91e9a0ab478a405980da074c21085090c321ab497a88d9152a0fdc302806f216e01640e68ebb042a5972284c06d0d5a10842fd861907ee482424092f503a60ccc0378f270a12015c98981050af63aea356c61903a601b4355d2f50d5301bc790461988421d4c30c46a5ac9a0bba30cc06d0c3115262a485c28d3739540688ea48c33074c30c869b080601a40ca8e348d3701a471f461983a601a471c458d967e50c22a8c2b702122a02210c42103a600c42a88fb500d63d0a2a8c1d305251376018808088cf087c1128e4e88434bd40e9803105263a040328f4283a74e140e943c3884e3efcb308fc0858b409481c96612059077621d8d0883a707743a981d2855b08d415641d383a6077446c803708420b142a884672e510b1646c803707860b1426e8853204a40e408c84350a321c8c84c42c59ef23fc47fd81190a321c8c95687d5212e12dc21b82c51dc910860e981dd11b200dc210855108ce077401b88d903a61084b9445519ca23a4c7318e73005615640ed822b2756573415b81810b86389a210c3c30842004426ec225058a13742ac963c89bb538caf78ef488433de47f88119255a1f5484b82c511923b947cb8ff2878739447498e730ab2060c10f95cd2122075c15b91531c4d0ede2ac94b31a3d074e0ee875303a50b761db8e5483a701a416e81dd11b200dc1e188c9267e5ca40e98a3108060344037883d1cca109c430935a87875ca472b83c301c259542f2830722a50f0e1e1806f1c950f0e51880d1107e425c0378e6505be388216ec2dd03ba100c1e18037058a087c0e943c391b200dc16281d3005659cc0ca83b11d3a38a4420855907850edea9c8e1e83a7394c70f811703a50b7e08b947e85bb0774726821f1cea19ac01b82dd1cee39d42fd948311924cfc73f84432dfa1c8c5d3863119c90b7620181991c460b16070821ba40617920eec031010200c4136804103ba0b742d683a900d219ac20182011a7639c4727802b058a038409485f922a618240ba8431005a488c098821b07610b1669d82c485bb00c416e8f831d02405c7f2855903060d9477882df0b250b7601880691ce23a1c72785590306087c98f909103ae0adc2c98e2483bb00c416e81dd00ff01fc6f842dd806216b416e83a99d0200447f242dd80d239c47418e4f005610d41d8883f212e3a0c2a88e25022e3e5c6b08e8511923a320eec26d008200c41e781dd1f063a048098fe5044253e40dd8ef083bb19ac0348e711d0e393c2ac8183043e424498f82b703ae38948fc92c882cf43bc32e4081810246ac7da408180d201bc730407f80d234ea018c07f00620edc04090bd09ba098c335823f03ea0a6c15080b91b1e01946a140b983ea1074b15408180fe02e426e8081236e098a040c07f09ba4bd409a80b9006219ac10f84ef084a15640b38e3d03ba02340404259805e04dca4841dd80fe4bd426e8031017219ac2fd8135043e1094277855902ce0fcc32c96c905c21fec74888452719059e34d84a6817301fc01884dd01722a5413183f700b20854178818302ce01ac7d3855921220adc04041679e4a4bf479a40b989ba01fc01892f509de0b74046813500fe02e421241358c32394205cc07f006213bc34e8e3d0103034441c884509aa) (q (ReplayFast.packedGroup 6 0x1be40d1808a8073024c02c80370d8e02bc09795a30df2110c0518017011617ec0dc81b70072189495982e1093a03bc29a808f02fa0e6c1728a68807301640db8019037200dcad1823908261acc2a585fb0c76537c368838f017e00e41cd8c0d149d00e6076803902de18f4639915a807308e420980370d6605f429a849700721a9c190807c817f040c698814100f902be0458059014600dc04986c7002e031413180bf033e00dc184942129be2b1420986b301d20afc0a080ff111205d402180af166e0cfc33e40bf80b20c24a1094df0e56011494380be818b016400b872b0146024c0dc81b703f2098c00c90cd093a126c29a8177011f010c82b83c4802f022c31386290472104c01b86b300b2024c363854b002e4acc941808f08865154368408f882600dc35980450886429c1a5408b882600dc02c80930d8e028c2fd808f025e568c045863526a20314365408b8126016401b86c7011e04bcad186f90826053c0518215011606a4a108045009205b40b780f716de456c9c483c116be1abc367408b80b204bc2218413006e1acc9d895a30a9617ec0e381eb033a030c36485bf06d203cc078808b0da2418405986a6838f016410a812f006e053c2fd8045277605b40b0816f0ca6126c8ad80f71912110c1c1809719a903de35e86cc811f00dc3638059011e18d407b8309284103de0478059036e00640e3408f882600dc35980590d8e028c2fd80f7061206a4a1082c7008a012431986910d1a0f84178808f01fe0de40a1803f20ae299a07bc0590126028c209835903f20d44216863100b200dc2fd82e101864acc07b94d504c510b602c819d082600dc35985fb0c660f848b1831383f20da403e831306f203fa1acc413006e1acc02c80930d8e028c2fd8045009206d49dd8185011e568c01f83790a8a05ec8bd85348397104c32787612b49068e022816d02c205bc0e540e98d864b2c07f40bfa19a4ffc07e401780b200dc18485fb0c5206a40d18017256601141ac80bf01ee1b4c17094d501d10e3e11c8413006e1acc2a586c308590c260fc830900890d461cf854517c10c4e178871306422e8487340c58bf60de40a19361174244a433040938146104c02c85fb0cd23334049803706a207ac0218597018a098c18993b122c90c4e0498413014619a402c83510626010c01b859704c603149fd85fb071e1ccc3968583034e0bc488c845d2de210a4830837902050e3e334863524224464061435180b2024c20985fb0cd2333436380a32a9a023c06f835122ca00f4ab8435181461b1c334809300b2023c20985fb199a0d440b78161071e1ccc396849e86a30164209866901461b1c049808f2a9a152c35a80372a9a104c2fd8669199a4bfc9088351158a18dc3da91190eae299c8374351aa9a1742047cc5d025e0d4452f808f2b1d0d462218350871f19a497f87bd0f722b143ab875127764762049c4130bf619a436380a300b2024c399872d006e011402381f903d6110c35085bf078210bc29f838f22521e44991442f83f2508401b84130bf633342a586c9247a4d440db86a7003210ba1c7c7330cd217ec29f817f22521e3c9914093882617ec33480a300b218d401b804503f207ac91e80c3033a06a413185bf0daa17740be838f06d2024a2eec5fb0cd201640fc81eb0b7e1b5436b817501e2177436ccc4118220cc464c46d78f3a446c33046d586f228fa365d421036e006432946c98bf618c436480c2893f152c20985fb2a9a4a0c35382f1093d15fe2bf8e2d022e3a72362c3c31cc51ad62fd8ccd0e661cb494182f12c6d072e36384430cd2104c35980a300b20d2c36994df250e040c96581cb22b61ad436086c50d951b4e2fd8629002e1b260799208869708e42a585fb03721b44314928324110cfe1a5833f18f919f633e834115b21ddc56e467d953e2a743b78a9a815f02bc33e451d8a3a14440348e9a866f1b246248c03066e307a367c5192049194e209946102064b2c1788661064209822e8c413006e1acc2fd93f30ba24eec03e83790ca603fa2e8c41301fa0404a3091290ba10f0e1e18fa6899b30e42668c2e8d9b31dc7fd902b29f23bfa365cf0d20223ac4a7c90488d932aac546833115051b1e02c80a50d4105de0bb96f502fd1b165838bb717651b0e01b84130c9e42841e544978826115c24b83cb0c9e13fa360c219084d1afe01294fa8d7b01bc21346bb81c2595235bc03722a51ad65a5951d1a0a1dcc64546b38dc253c2358c38319111abe2918517209109f6357827d04e22f7a357cb7504ee2e4a356c6ad1fc63192356c6ad067a0cc461f46ad980e0cac60746a597ae2fd41988bd28d43028c131c26301b701b406d469d86f23334471865386420bc231bc0170c6918661968c40864f0ce41938c08858b3a4c1628ff48b8b17142eecd8118760c9463a45c5992e16bc64a453f82ee05d43d485c50a7d15161c7959b06e24c8a29fd59b0cc10de61be83790cc1024e6668be1072a45948308092894b129474781171c4d129608c81131de910ce74785dd1d210cce94180fc853301640fa81ad847e19ac15041a78eaa14c43dd40f59a0633fc3bb8c88818319ac12f93230eae43ca051c0590aba028a057c4331c66045c75140a38182126c19984130bf619ac666826d00820164051812f015e15dc3158d4b0eb61c5c0d381ad01ea) (ReplayFast.packedGroup 6 0x4f642d4837f10aa1b8c45b8ae30aee18d410a80812e5203ac05f81d701e61b14162810304b616245fc410380ce3a5a079c51d020601bc0794103883221943e2887d0b761e24391806f2b7101fe00b80af0062215411f8391071618d42a6807f0206055c81f90391d323fec2c4802f004a497a0abc1f529de524c8fb4103806202bc11f8635002e15dc57180fbab120f3c6638ccb0ede332203fc38b072201fc067c1f500b102be85e8031015e031c11f801704ca085420b972901d6431c3b492750e1e1d8c17187110b52043431780cf03522d7c0798383162e09d45ef40cfae52033c07b80f39faa3f34b308e68819f17140e540c7a146067a05fd2c729dd02be01880170c6a5414057876924ea0df405f8157058102fea778013020502be8c08093218e109c00b826504f900c685e80170062562485a8037015e08fc13280bf2b46456c29a839b05ca0dac1b780c703521a9401c86bd04b640fa063c04502da00f49dd80fa817f00c4057823f006e15bc2bb81ab2b4601141cd816d0cc60b9c1b5928301fd02be01b8017006252dc31a95050d66568c05781f50a860e6c1e5836b223202fa057c6350aee15bc0638045003205b43318332806300c436d86dd218e5252018c0170062024411f826522b614d45b78d47084d02468518087216222dc01b81b50afa1bc437c83cb0d220b6422e408787ba0fa2018c6350aee00c4043815701e5021e378915b0a6a2dbc0578426806318d42b794b7002e0a840ab803105820dcc14e4059816648c2018c1a103e641640f480cf17a1005e00b8031012217ec043805907e6496c93380808123021c02c92670062005c048808084e3088c13f4261842e2c02049d0a30125032e37080ca845f01bc27641f788220cd20d6c56f0a41068e31f8cae82cf2f148cd41658472185a097c02b275503e61118fd281e30bec1ad40c19e3644ca05cc40f25d1024605c8059010e15cc11f92db2dc254ac060808700b25b842b9866703ee4cf496d91090c0a00c400b8a55012102e6043805924ce00c400b82990101021e02c90bd002e00c40408059217a016411f801701e203e433485fb025e1e44043926f0cb64c8c89882890365021e0978031002e01fc07c86050062005c52a80f10f2219a40b2805907260e3411f872d27d602e48fb80870cb903e602c90bd045e0ad40188017045e0fcc02c80f924d6020207cc01701e208bc39881a30ece187c0b380f9217243bc130865c81f3005c078822f0e62068c3b3861f00b205940d6859301f108be0188017010208bc20a81a3002e01642fd866b047e3c7c66681f50aba02e484d865f226206c2117c031002e02040d180590bf619ac11f81f50aba06b493781b91e3e426a0d6c05903ea08fc33581a30062005c078816726c2426c0d891310cba01fc05c416582ca0a2432e41a380b242f40188017010204be09781f500b104be02c81a3002e03c4097862708c504be2fd8059034606b40974203916e445c9638317008906b61fb9710825f04bc0d680588347016400b8031034603c430f80590c5a46020e6d2c72b45072e6878c910efa34320e3c0071e85068e85e808082cf0b8c1b8836d02cd021e06a9131010e4a5a0cfc8b7079e42c48538db681e3016485e80f082674eec05440f181e204be00b84dc81ef0e0c36c40ef82fa03bc0bf40f38a6a456c31e40f1802e01642fd866b047e52dc31a8ccd0ade07d415080b90cbe44c42d388af03620ba41e7803d008d02e602c823f0172005e46c801681db0ba422e8a66802f1d4c00b40eb884e1af4074c0671d31031ead19153252d031628685231f81024e45b90b10371023e13880968117024c045808f2bfa3d2a059c0df007a4fbc837403999fe00e468040af99122ed413c8b58814700a4714409385925ac47a9408f8a2a141c7a4408b8a523d8c2888f54802f016485e80590a96005c2bb808f0826005c02c85770d8e00dc35980a3006217ec04590fd1e3e024cad1839b018a037c0b980b3015e01f2059c577016600dc0248413006e1acc01f80eb27dd031602c803708261acc0188045034202bc1b4807c8117005c36380a3011603ca059c583006e4294022408b882600dc35980590aee152c2fd95a3058e02cc06f80c702c205bc045923d07c218bc0628043026601f40748596818f016401880ed016601642bb80372b460b1c20986b30a9600c42fd80c727de02bca96869d20dd031e2bb854b0c5e022a059c059006e568c20986b30aee152c01885fb008a07ac0d080af018e022c1b49283026618ac17782b101e202ca063c17506f2031c03e40f38d8e016400b80a318ba04bc07980f703f206841ab40f788860d4a079c12f006e0164018804501db02bc0d08413006e1acc2bb854b0bf64a0c18940eb834a18bc3168689082600dc359923d003e080c95940e991864462062d52d0ca502be3028c05155d024e1cc919929c1023e310808b882600dc359923d039900e63b78d02802f028c20980590bf61b1c04980370d66022c057812f2b46005c22186f900725084163863b0d22023c0cf801f06d20afc07581cb018a05b489b8c7314d103162219729025e053c08280c50d8203a437380ed012e08bcb3940ed99060d0467440e98432449c7e68fc300521c8c1e882cc818b2cdc07b408f8d8e016401b80af025e568c01c94210126))) (q (ReplayFast.packedGroup 6 0xfcc71382b7019e16b404880c5079a0ea401780be818b10e4286876d23d6082c07380c5186630ac59d8173218d033e7288e27056e3a4400b8e970e9239cc3b68e9300fe15646889299187903162868439186612fc61540bf9ce600ac1d280171d2e060c10f9221102a0a1c03d87c0816700f400b80390eda09b40208031017e031405980cf1a9a3aa406584f4819f005c3b680cf0e9208040488b670056347c42f881310760ecc0c7922081d7217c40982f2819f356c06595391c61032e10080ce8167031401580cb1d5202cc75240cb80560edc7578d1f2a66217c716883b0b8e596a062c76d1cee39f469b8749018a080404880cb019f0384094860922a6488c0ba81cf28b1032e71182b7187a0b2c161942b0e720c1486340c59cee39f43a483f30eda39e403f86e71a3250ac85890a3187a2d9c0c88d10817f005c01e80390eda09b402080311cb639543a480bf0122354466583cd1c9d02fe72a8511002e396c3a48e4d1a5e0fcc3b6807f10a6347c16e886502521824373887d15ae326c1a18782807b02fc55680bf00d21db41368041006200f411a80c5205a03442b0883902261f6c77b81d901c2179480a8037240503163b6826d008200c401c8069017e00f4062840b0e9202ba062c235002e382481b856102263bf4070965b05a206ec1e780370b8500f600b876d04da0104018803907e601fc0348f911f16214c3a4803c817f01a43b6826d008200c47f980171ff21d2420780af1ef102ceaf6927880ff1c3c3b1910b29e500f63738d19216a1be485895c3053d00e601c803d1ce60e9474880171d2e3a3c241876d04da0104018804b1ca100f601c876d04da0104018803d1fe6408c7c5915b0e46046421a9098807b00e43b6826d008200c403f803d0e92102c0438f89015f17dc12d928d011f206c3244087844a598201ec07f00721db413680410062005c814803d1f2101fe01c876d04da01040188ff100fe3de201cc76d04da0104018801700d259c401c8e771caa065474d403980d21db413680410062005c28880870e9200e40478e5300560edc74e85351a060246ac494412445023e00b876d04da01040188069010e1d24288876d0e4614d4680910b1a0500e600b876d04da01040188069010e1d2401c8e7509061c8c047876906fa442ca208af8811f286402540879cfa396c750802b0e4610d4696407f804608d4a8340738906012e20781830bee096c10f885a807b08d4b30403980d23932018d0bd009603ac02580310072038401e87310e7204a4a8980b50d4e4fac0c3929d08be12fc86a8b2f02ed00f601c80e1006203cc025808722221aec15e853507360b940bb942914d100e60478031007a012c01c94cf00e613140b5951680e7005c88580f32212533c1f98073178e01fc0658be080ff4eec254407381ea08640624039811e00c401e83f301e6012c00b910b017e12ec01c942106120c1c0594039817e131401c84bf2e52005c039861d015e033c6088417065e01fc0488c40815f0e0c19d91270872309a039c0bf098a02bc9a9807281eb31841968c2e811f00c401e804b0e6202d40cb403d806203cc025801704ca442c04780f503f2456c29a803d07360dbc5f8805f15e503d60798017221603d42f394b1007a4424ae581b481eb03cc00b910b22b614d401e9109258e06d4022857d02da2d7c2bf8ac0811f00c4079804b002e0994885862d22b614d42218bf1178e023c66a40878062021c079c0f301ea07ec8449289039903d6874820281e715cc31690f1222e22dc07940cf86be02fa048c091077e55ea05fc0f5017e1e043bc8d18817f03d464d8775192d02ce00b80372392105c30e810c815f4d440db801901f9024644382e705d9021e00b910b0079012e11f8017015e0e2c0fa804b05d60a6a039ca65098a01cc5e3407f98f6331c3bb8cca80e71334193861880970e2c1c880ce807b456c29a80f480732b4c1de8a988063005c018857300720fcc319870f0bfa0fbc9eb8243010e4b6c07581fb007a012c2f390c7217216aa025d289258e568c0228b3b284e58ca01cc03127ae005c96d826504860854025958901d607ec8ad853500722fc413a8b58807314d48ad972900e632dc5f88d03007217343218cfa80e739b47e896611fb1012e01893d704864b6c2b9801704ca03ac0fd915b0a6a2dbc9b99289258e568c8a98b3b19ce351c04b403d879a00dc6a981fb009617ac07394a920ad00c6018803d02564ad201ec03107e6005c04880b3007a105c03980fb00fe02fc31985ff149e0f3c8d3839b01970dbcaee40bf8c36043203fc09100620fcc059807301f602fc85c8017007a16a40d686350c7215dc2ff807f253e032c21e83cf02c60cdc0b8816d179d03ee1f983ef092612449f58632807b02440598017006203ec85c83f3006e568c1cd82e502ae01140b68173007a133c2688cdb21960f9c1e54157835606740438633280a151cad240fba172005c1f994b70c6a541431c856f24e617fc05f80cb006e0f2a05fc4cb02e2134a059c091072202cc1e7823f03ea41f42c99296816708fc04894b7071600dc8b886b30165024605780eb0062005c04890c70ed249d41be95dc8123031c00b8090815f08fc8c0407f8bfe0c8c1ba82e722fa065a018d0bd002e02bc03f8031017e03ec07540f3a38e568a05fd0b9002e) (q (ReplayFast.packedGroup 6 0x140c0e980a51df5072e7c781cb025f140c21a8037090608ac0979035079a011c8c680d31df60b7c08b82b703c504be21a802b0ab2076c09793db06923dd20e5c02b203206ee21a834c801f01bc00741a98a16557a0a8c5e910ee49da007c07703523fc4241840d0462054400783d72a52227484f9308836b09945f441ab8a06120c0708e1b02624f9a0d4c077074a06a4206806b1e9206ac11881b52d6640942aa931b07b247bc05280291de906d6809938d108e20eca5e80a51de906ae7c481ab006e06d41e688d9231a40a477a85ef036f10e400e41b59f12157c015822d204a076cab185b91b0e06042c29029003e104cad241ab9f124bcc809419d9ade06720d4c07709060e942f8961b10e210d407d419d881a120c0ce41a1824e0ebc02a843108bd067e21a931910ee03ea0cec3a5263506460178405271a02849488862831f103401785f1014105ae214842b0201058e1248bbe82b30d0c19e8a8882a74d748de827282a317c491a8aea824b3e2415b8ef481f7120c281959481eb2cfc9ff40c5806a00cc8b240af845a08cc728408b8876182c93b4077811601dc05780f5018903de2218097194d03d68bc8fcb08060aa47eb40cf886a145ca5e8117272902be037808a80ef022c03b806d1e5101de045807714e5022e7e0808b205e033c0578ff31f8241ec7c580a51fe6408c21a84430b46047455840f381361fbc25a408b819e45e404540cf9f82019c74840af9f82022e0358f4a810f155421a92e5075d01fe0348cd080b71db401c805b00fe01740438f4b1f820e1c045839f024a471454c408b9e96022c29d818e810f01fc01c876d010e14a4067408780ba01fc02d80390eda3ca4043839f0706125409292b51e3242dc762865127a1021e03f803900b63ca43b6808b0a760e7c358407fa5ea017602d805d00fe0194748407f80da017601c805b1c8201a47a5405b80721db400b805d015e021c1f9807f01e60e7c1c08495024a4ad402d90b70ca203d43a480f71ede154476d40f59f22154477e40f380fe021c1f980af00ba00e43b6801701e61d241cf838101ea03dc0328e6281ef1db464d876924ea1c3c07b40f587e61db400b8aa9193503ce00b80fa80ff4bd400b805d015e021c0a8803901e61d241c283f30eda03d42d68159047e01fc0a9415987e6005c5548153826e064207ac76d0a7a005c079840b0e92145407a8215047e00447498e51026e060c2fb82f304b6491c40b8813005a00bc43f88ab1d0213ac32683cd089616141e440f5802e03cc3a4838507e614543b68aa901ea323a0a8c08707e60544120935682a3017401c8424810f02bc28a80390eda14ec043818e81f747047e34087a5ea021a07ac1370b1a2bda043c0f5015e01742208087074a04443919474810f005c81480871d2d03d6057805d00721db429d8515002e3fe407a8749084a0fdc12081532156087c7bc40f58a2a1db47d38ff9070e1d2407a40f380ca3a5a057c05d00721db400b8f510e9202bc79285b501f502be01c805d1e6a05441f980171ea21d243b680af048203cc10f90bd1e2902be3b680171ea21d240a8840b0a1a38f400b8f5102b208fc0578f1482b30fcc0b5415395522eea0a8c3a5002e3d447a4848302a605447924153a5ea005c7a88f49074a38f40128f9e80bb00e402e826d0a221db41cf83830a7a322202ec03900d205640b1815300ba14443b680cf8a7a063a02ec0171e5e1db41cf805d048602cc787405d8e920fcc288876d15522f2464d8d030682033c02e41538eda005c7368e370e92054a0b1d2f502b201a401c876d002e33443a4816302a714f4288876d02a5058e00b8cd102c608fc0598e3482c71db4288801719a21d241f98162832f01b471c419195f6163464d415980d200e43b680170a7605620c7c39f070232220a9cd0301ea1da41be815315e50566288876d02b2173c97a8cd082d7005c0b1caa92d0d05663a48d0301ea49d48858c61065634020abd37d096503de88582d501ee4c4431940fb84da095407d9441193642e4136825527b22ff20a8c40b0bee095441491fc81e72aa45e440cf898a346a01ec02b059a3a8201cc039007a033c7e08067270a3a42067c03901e6033c3a4825b0eda005c1c180fb2882054464d40fb97fa56245ef40cf81e6033c01e80391f4e45e43b6804100623dbc1d280731f7d03ce067803d00721db400b8e071f8e00c47c89179002e0fdc814856b217e3bf2067c03d019e1d2420580f301f6023e12d85f7011e422a07ec7490eda019c7478433090615ac39187851c4e238443994a3095d03ee3b681590bb600c2079c0cf0e9200f401c876d0082398c0188f6f01e60fcc1108017048a099412d8aa916f103ce01c803d0eda01040188f6f1cc63e9c1d280cf08163efc241825b2949033e01e8039002e040c7e340b38bee096c1dc82f2807b4e1401c803d00de031201ec039002e00f405980f3019d03d66819589191103ce1039500819f02cc00b8039007a01a472f802b076e39a4065d5331aa2449c9f08080818b01a473340b380721db43028c05006201bc048c0691c9500f6034806f1cd900e697a876d04da0104018801700720fcc01e80b31ca23a5c7488e731a861d2404880cb026a3a4c03f85591a22428c68c4091807a02cc74880171d2e1d24739876d04da01040188e510072) (ReplayFast.packedGroup 6 0x684014800f0806109c166825484f3096412791272e5252f442187d9015b08a4056425980de068212ac1f92e55093e99f800e84873f148bc8fbf1db63e9c2989179023a36c40a18c7302f61e4412241a183424e140d0800f04864cfc8bc903d0e823bfc8bc902b1ff6092608e824588865c8a121c00f03420816298811d1b62050c9b892cb18e5063e298811d1b62126c0a1818f22f5068600781a11f4e4cfc7318a2b1db5068600780671d3208140d0800f00ce08147478e73086a4cfc2218017036a3a5a0d0c3f30a5e0682116c437086a3b92102c00f040a398c1168113267e3b6a116c00f040a109c7318fc5119208b41148fc704863b6c05687d3107a52f47d34243884e14c47d380250d7e014c21887d72bb613f438c9578845b08b47e24241874a10d41ed422d9f7e08a4b018fa6827708a409d4205801e019c74c8531040a08b4103848f082204140a195c72a2d08b60fc8207a67e1292102c8c91d2e103c12b8e950bde081420880370a6208c41038e8f091e1d641168e271ce610e4119801d1d2639441e69070846700a48f7422d81c204a45608a71144629e4239824f08ee09a4558925115a60b5c21f86f6840f17bc01b93b3113a2284436883d0c8e16141e38e73079a158c749420591924cfc10181f91d1d080e7138e971d2a4ecc450883d297a39ca0aec15d1ce507e6298814324b2047c0cd80c902f61e4427c419b891e050c92c91af031f03243ef413b8aaa129a07bce8f00ce3efa007c00f270a03da09cc505033503de0078017031e04e409d8427055e398c7368d3301ee07e473240f79cce397c09f8e2101ee52f209fce670906142c0708d33055e5c640988141027e386c8f18b131cc107a61ea81e8827701bc09c818f001e34fc74c8d43027607e608f8b6a8277005c7488e8f1ce6120c74b840b074a04ec713802903763a04b598f031ca106d612b81b482773a3c07085030906350c69f97190262050409f8e1b23c62c4c7404139831e003c00b8139084e398c72f8e691cda399c28594ed2a72217c710883b01a204ec0f9c0a51c9504ee39b85330252576ca9a9332827301bc0c7800f1d32005c74881c31d2e095c7398e8f086a04e422181b4827307cc01b8e8f0a0639cc21a84831d2e3a4c69e8d4122a6075c09c80a51ca104e620583a50ab20344015882b0b72210441c85f30bea162c32087c510b213a42de84e5027604e422684f083e739cc7498e9701023a04052821d1ca107a61d3939883a71414a76418f80d2063a0e7c5330341063e007818f01d2109a0c7c01700ce3f1c7e0818f03863efa0c7c18f1f4d070e29981a587e6068639b91ae831f10d49ee80f7a7aa20e2040ce971d023a3c7498e2724ee01de931940c801f01dc007808101ee063c796806d1f89063e8bc81639f8a3f3c7d781631f763f3c7d78505090636c404881d31dbd024601b80e12caa0214052918d22a60c1c0e1809082c714142418e1b037604c4014918f010a3b7a07bccb3010303dc040800f02c6063c03691b71e4d063e8db8fbe82c701dc00780f702c6063c03686071e41063e2418fa7074a10d42068037031e3f0c46c83cd1f8e41c42f78f6f2c3620e498c418f886a0e942aa818e82c7120c1498f2504b23ed207bc077001e020407b8162831f17c441540f7a2f20ffc0c780f72d6606947d48fcd0a16155420c953910be3b7441d81a0834b0ffc15440f7a2f20ffc07b8fa903523dc207bc17922f206941e6819f01ed069639486071f5a3dac2ab959d26b9063e8bc818f034a3edc7d4938d108e029441d8edd012e4e820d2c18f22f20ffc21385050e52069404b937d0a8106963948505090645e41ff8041217e049c070819f07ba0f8c02a83cf042a117c92784310d32004c01a80330a82482c8b282ef10f221c40ba84fd10b204c41bc957909ce11447de419f824e0384b848054831f45e40cf9179031e3ea49798f70833f3e947db819f1ed905e610a8eec82c73e9c05ad1791f7e10d4394819f01f606447b788751f6a5acc41e85631f8502461e6820481035ca41318091001e109c03b817900d2058c0d28081016a01048f0938b25e6211c725883b054a52f489341639cd215546a88081039e392c11b8162839f02d41519539224d069629983cd039d05e60078427012201dc73182291b9214cc08f81792bde3b6c151808501c243541ca929a82f3047c2998fb51cc6372402095ef25e63b6c7b780e102f10246131800f00ee0694034809117ca08dc0a881e91c9502460348be50e520544ab2809103d3029489341a5874a3efc731848302320094114840d00a64c5c3e7400f801e46dc0d2972883b7076c8be41a580de06920e7c50b196d06960d281cf034a003c8bc8cb283b7125409192f7098106960d2800f236e098a0ecc5ef003906de86292f7017a05320d2c00f22f203a4007917900ee06942ca80b5036e07eca5880810396019c2a98cb8839714cc86a80c522a506de8bc80671ca24bcc040803711b20f3474b918d0bde06dc35141a5834a003c8bc8067016a3a4c2aa823102c60a8cab686a282c70e8c0b141a5801e072c8bc807700ce0204749855504620f3c5cf8cbf08a206943018cb0839735bc1d19179015e058a007c00f039601bc7fb41cb801e072c0379026839701bc00781cb039f01ac7a741cb80ee003c0e581cd8906))))) (q (q (q (ReplayFast.packedGroup 6 0x63c8174049801e00ec336801d04ca07ec052844304aa1ca402485d5023a36c405783e100f902be3d887a7148a09d45f6407d815e1e949c9817f2776039ca104049a34e067201fc03f207a41ec7c9403f80760074007866d007e0954024800f003a00ec03e8037079a52c42e59551078d02be5f68277190901f600e800f007619b401f80fd00fa40ec80c8f8f1df6095c01594bd037620e481787db108a14c49cd8db080fb2bd47c895c51d9d00fe336823901c2049ca098013006e00d401980ab08621a648b2817f02ea14042988131007e0126813902903b23e2201fc12700aa085401f901914c240ba01fc72915ea3e0c0c88f8a8077007400780750cfe02bc097803b204e40942cf8ef50be208ca01dc44304aa063408e88c900761ca40e6902e807708e401d805707c2104c01b86b311924fcc024804300fa00fc8b2814101fe05ec1b987a517da09d45a9407d94ce4464a30404980ae0f849f9804503d601f48b290088077104c01b86b30076165c023804920de015c02a83e101861d6488c418d879e469c0ce8efb023a06320cec729195650843d38c1518f20c9413b8c4524fa2f8a097c0a5015f0074ab98255088604bc1d18247015e08ac813937b174902beab9800f0cfe01d446480ae825f214c5818f8e815f04bc07e83a3079e02bc6518d6f205d04be07e812f1f1e06747c5412f95ea04bc81740fd845608c47c740af890602bc7c781511d9d02be0578509022e40d46b7872903b902be57a8efa803b00749d6408fa0e64862040c749011d0076007801d0eda01d40408e8f015e03f400b8e97081e17dcb598e81005e02847488e8f086a14641278875107a029493b8e2681fb0204747800f003a1db403a8e950d021c7c46c8e810a3210d40c88e9122ee228c84b824e815f0204747801d1ca202bc28c8435002e3a5c12b802b1d1e0e0c115872301fa081c127887910ea207c416883d05024f0c1da40fd802e03f474b410388224fea07ec0fd1d2102be7288e950e3e02bcab240f781c22c4a040d70b01ed01d634280170d0500769d6807500ce3a640078e8f086a19cc74a866d1d2e17bc00e8e51014a080a03ac07500ce3a4c7478e99020602940408e27297a210441f88b1212e3a5c20782df1d221044298849b028613ec3a384f282073a3c00b80871d2901d6033856c801f01d4007876d007206d403a938500ea003c081801703ce0a2413e8e5f1cda54cc14cc0a51c410a260f3810304fa397c7328e4b04ff100c0ca427d80d2079a13cc221219d093e103965883cf040c7d381bd9cc6188c7df410380ea040c00780390eda06d6297811f028657740bd91d50642293a081c06f00ea003c01c81bd2e524cfc2218255002e06d408141bda70a01d20d0d0a7251242c4851939c82af06f48c383d902ad031e37385571a1901d60078075018e45e40d081e71f5e3f3c1278723019e029476f424f880645e47e781951eed079e0d08075018e45e40f38fa90413100c15441e780ea003c0d080c722f21db40f387410e42093c01b96b32b461be468b84210eda0824201831f083109668a08aea849f45e4007876d0e4208240c5814f19920f3c2d681fb16ca078440687c90806106442f885d228220ec4228aeb1f6e52f49c58edd08a6038452182ff01b1079e03a840300ea0684007876d018e45e410487410e42340429a841910be20ec84a8f7124ee4cfc76540c79966068403a81e704b201d400781a1049e100ca7f885f10ca20ec3e294bd1c42038406392511cc2354499f8e66818f52f471080e1001e1db473485550dce031c2de80372311096603a81a103ce01d400781a1049e392c29184032abd093e0348074848b0ff4aaf40c7879e031c6634205a7ea454a0d0c06f00eb01d48bc81a11f8a003c3b6874122f23efc7d380b51f82047499f82451db501d60d08e631f8a08a40d08fa71cc601d4af841af908213f4306407581c206847318fc5001e08a403a876d267e0f0a0d0c1a122f208148138ff7035e3bec21d800f0eda1d041c181170e46110c28c8ab519b205c464241afa17e0f840709179001e409c3b6874107061c8c0d74205834245e4007824f1fe20814221822d04b108160d09179049e3fc4007871f217e03841f08204849f003c0d09179049e110c12a82598eda1d043908ce484ab08b467c424f8342049c02a8215001e45e43909565014a1c843b6874100e22eac68042058eda1d041c181af9932595444492d4834332cc007876d070608c439080671ce606840d78e2700522e2474982051d2214bc24a811f0286545c12788d908225aba127c11f0286545c92c84950a5e066c064870d2bf613da102ce7300522e24749815d1d02236474b95790e922e2a0aec45102b906be00783830e42019c0d080e100e906863b687411d1e326428c8d010a6a44dc1038ad480eb1db499f92d72caa43b494481af1112431a007c00f04b2109a007c075040a003a0b3c84509aa48ac9c5407583421af403a800f0a6206840b39729049e06942988e650a2e10d499f844319a9093e03481a080eb003c2988167034201d4b948403267e32e401482cd034a5caa0b3ccb304b209e40d0800f0806093c89384270a620abc72f84390052095420882cd2e56123c3ac88c91cda09f41e68d5327f6329c22c84570b3a111439a816684fb00a46bd8e6884ab) (ReplayFast.packedGroup 6 0x29404840b582c63f5a048cf771ee203ec7b940498036014c8bc803b0b5a003c31f866d084e1d040488049012e110c6558bcb0b92177c2f18cdd19c233a45a98301055501260299179001e00ec3368127033e01542f18049048d024639087231f9d01f6029803b270a006c7e28dc9001e08e405a8fc100fa1a04298824301c2049ca0980c502fd01f600d8fc522f23efc00788d90cda1d04adb8f6f03f601241248eda80a700ec00d800f00a6005c339842700fa03fc1f9812f1cda5404a99885f10ba388441d884501c204a404881fb0ae604cc06582bd1cce14bc0bb40918252392c048802b1cc20ec49c5843129364782097c06900f903fe03e801b001e00ec0298673084e005c0348e6d1cca4f94710933f027d01f600d803b1cc601f47da8037079a5acc8c68f6f05723b6a03ec01b0076014c03e80171f8e003c339842704b606d42fb815d1f8101f600d81bc80a7006c01d800f0472014c07f80691a6639ac201807d1c9607eca588e611aa2399c09784270d0253fca74885f14ea20ec2ea94bd1c4203840948715179a04ca097ce611aa207e473340ff80a6003c00d803b00d239ac732807d0e52392c067829880fb08dcab2955b0e4239b433686bc80a7003c00d803b047237247318fc50452014c7df807d084e1c84ab28f6f2bde03fa03ec02500363f146e4800f047219b47e385ef23da15c47b781fb2bde072c76d407582265142029c02502321ca4029906b0faa0f6484b8435096900ee00d803b00fa397c9c2801b00763e9c03e8e5f22f23ea420182a715d63eba01dc00f00ea00ec0e1803b270a04bc00d807d0806399409c801b00fa04bc7328403032a07ca09cd5ad1c4100ee007807d003600ec8bc8d331cd239ac09c813b1c42063e01485f1044e47ba09dc239054904e68bc8e6b1cd215a4725403b8036003c33f812f00ea04ec7e7840300763b7c21d8139093100ee052803a827700ec097801b0276063c2f8822723de00a40528edc831f0824097413b84123f3201dc12f003600ec7e7827f1eed00ee00d813b007615a47b84155856e0f3c0a0c20b183100ee00d814102761554adb808b00763b2a0a0c01b00fa39a47358e650aaa022c71095b703e504ee4298fdd2b6e3f32097c07d0036398c9c2801b00fa398c7e191791f7e3f142aa808b00763b6a03ec04f2e5201a400d807d009e003c03a8fc3025e32cc112813b0a660fcc39b84952bed04ee00d8fbf014a577a097cdc9001e08e42aa82290276538c0898fbf01ff0a9476d407d80d2003c03a801b1f8603fc7b781830ab20d9403e8eda81ff006c7b782ad1f7d006e00d80fe810352f48a494fe803701bc0a08067003645e41298081001e5acc74081551d2e17dc09786731d3205740c6c4df1d2105769c691a123f904be007801b22f2019c0a080812d663a040aa8265043207ec12984a10472053c125868115fa1db42998b71025e2db426b85d50bbe14ac5b98b771106231ca2e41558432094c00b866d1d2a3a642f8872122ee22743ed909f274a083c098831b2bb90506033801b001e01d429991791d26094c98581a51d2904be8bc8e8103f6350c748815d0396389a057c03727f60c6421191fe810303fc057801b22f2003c033806f1ca2060c10b907b1d2a005c74b840f24422bfc40a85850ffe421c74983cd0ce64fec2088080815f006c8bc80af275903a68fe94c31a3d02fe0978e30810339447488e9701023a62057c06f00ce050400d9179001e39447408253005e41ec74a80170ce603a405f8383015d050600d9179275a006c8bc806700de39447408e932cfa087474a80171d2d04bea9c8ea8820754e475240ff803645e49d640fd9d5654e47194091879a03dc04885cb0205030e0269703295902be8bc800f01c204a4a899413002600d46ae80a925360b5418282690e2a5a6c5ee4091879a00dc070812922b203dc94d85cb22320c6203ec53301c243541ca85e4807f0f3c0cf401b80de006a00ed2a7294e02aa00dc01d270a0074007801b1fe200fc03e8ee5045a3fc47fb82310e5212b43ee80911ef25acc7f2918b074e00bc2f88aeb04a635a4031889d090604c484f811d1fe647449b84091822e1ca415b80912a524ecc1ec8ff9096a19b443c8ffb105a0552048c8a111461fac84b80031f2e12dc0698ff30a024d6203ec0e1282600dc7f28ff103564cfc7f9403f8036003c33f80751fe23fdc00e803b1dca045c57588a3212e3e5c4648ff2807742fc0cf8091079d006e01d801b007e003c3b6868111b2409c00e8721046255947c481fb00923bd49de94bc807f00ec007801b0eda1a0446c801d0e820e0c391803f03f6012412a8443190a2d4c85c82750d722fb2024c00f047242fc070812722a647c4009803500661a64897920b241a05dc22a8534807f006c39183830eda1d0401d800f0d02236400e80fd007e09542218c8500923e3c77d82b7075a30a2024c7230eda35acb9191370a32336201fc0e1024e067ca0985e30bbe004c01991f1253602a48978305190e28b42378c9c8037007401f801b205640f43a080a508863bfc08e9722803700fc01d96b3001e19b402490271bf237d48149013046217bc12b802f18da163c0528ef5005252f48f688411072156c27e88b10fb62114ac6860f146a4e949e78703083e48b400d404980760074b598049039a)) (q (ReplayFast.packedGroup 6 0x100c0f6c2cd005200ac99f8e1e83d7069c1048e74839301b40378eba834f46dc0f581a703da072446c84ef0be2089c84e91ef113a0014014909f0422579432c41b385ca0ba40fb857d24e606ca0f6c1a7032d07ae8db81a700fe07ac0e481a7032e17bcb5984ef0aaa07b4113953b2bc2001444e909f2bca08420f6d6a70cb107ae0d3807f034e065c03695691c6907260d38292835f00dc136804103ea568c90a9604834f137c0cec411033714bc0a18dd30339059e0c2944525c24fba0acc66f00b207d413680410722455414281ed2c0901660fa826d008246040ff805882ab0e5c2979336828b08048fc83972c4e14c47c681a704ba1bbcb024081acfa214a01fc007001e01040ac8081007e05140aa8057001e3ffc11195650e421c642e0904882ab003c73a8e9d1d0619bc1229095049214040b38838828b02042b485571fce0e9c1fe82370916060c44e88a1213e4c5c3ff8db30902072418d96671dcd00fe003800f1ca600fc02b8852807f3dec2d68227028a00a401f8ed0828b57cc7bd4081801e45e42978155010206bc3378145001e19bc24784150a5e45cc264917903d608dc0cd41eb9c4639fc15b87210a4630bc4568d00835f311c0d78e788103003c24784150a5e45cc26491790c7e214c70f8e4d0cde100c04081ea82ab16b41d181f90ad2003c2d6917903f2155c24784150a5e45cc26481551c4507e6007848f082a14bc8b984c922f2387c7268e4f00524ed42018839107a2114430938b0832112c0e2823082b3001c007825703f209dc0ac81272e26038410a844704fa556c6ee860929fa05fc298900484fb003cb89821501c2049c6d5860929fa05fc2988f9c82b309f41448237053205647734299aab6111a0acc00f046e400c15b94fd200a0e5c33c96272b860b0c1388c11023a0562144cfff2ad2411a13ec00f1ef63e6c7c288531da20804a998439297a110c7ce884110720e5c33c853108ca13f44228cd519020854abc938b06860cf423683a084ef003c73a8ea11d3a3a0c72982452ab60804124821508c907e6007848f0a5e07e407084c902521a548b9966f2bf507e60fc827704fa003c100970324b10a0633c8e7e84fb45e473c8eaf1632556a13bc1f9079e088c13b852f0337559438c819a84ef003c10091791cfa53f49148e7e83f345e472d8e1f1c9a54cc0fc8e5c84af001c2d6825704ca00fc13ac2751ca50996070800f0a5e13240948715079e1b84b378bce84af16b41d1826504ae155c13b969104160adc60c42779dce3c1c9df8ef284eb39d475093bf1d05095e7bd8f9b1f0a095c76842658b5a0e8c003917904ca4edcb488cbf03f219ea134c02b19a509967268e5b1c9e387c12bc02900ee4ed2127c00f0525091e1268246816b10dc15b80d70169092e1fe824904960aa474e424b87fa4f7c1fe82a91ca5092628b8524848f19c41cb87550a62136a121c0e10bc908e60fc92590286067497c80c909f108ce200812e839f4bd403481cf1d6106ae26f81aa8463148c72e422d88ce393c7438e25043a009c15b825b0456060c45988150b625b42115c2f32902072210ec2f31c9d04ee28b813a843312540918314842f235498340e98bee096c07442078bde48d495e42038cea4b6c39b803083e708dcab241f1844a1afa096c12d07a64d2a04ec121262601541f0809c83bb35bc309412ba7d22d0a087c3f50256452cae4852f091e10548b9836303ba043a0d7c1af212907ae2978e5b028a39720f3c21f2c45078e113820c83bf047499840a7814e110a0e9c1d31d0907761fa83290c02104c09595c90a5e452c181836308ae07120ecc11f0a5e050c9b8914b299e05ea0e6c48b100607220dec31b0ac906d633a853316d60e5c7c641ab8a163a920d2d53d1ca906760a195dc83231b8c2f792bd0c1e16bc38c864482ef01b47ab4163872e14cc3dc87bd24ea50ac356415d87ca39042888e48827f142c753413b8a16410209cc50b22b904ce250851f18b104be995940c81ff1ca411b8b5c81f7570c1ae40098bde096c111818310b6002492340cb80be192a062c1df102902d608581e32d250246394811704e601f6167887880af047433784150286126c8bd93712596015c27f83e30cb61664064405388860484b8f40498e52157c98c804910820f64a8d404990f64c62023c36b06de534a01dd06f02f9006e394851702ad003e007801b270a5ca200dc00f00363e9c7d7803b008e23641e68fb1009245e4b59819f1f523dac76c80970e52145c1d5811714a101260079728808f003c00d8fa71f5e100c7d28d512e523eac8bc8fa90e52502c28b885f10e64cfc76c80972d31003e029938500fa014c8bc803b0036003c11c8049006e5acc46c83cd2962011c8c680cb0d02082c0f885cb0bae037c04b844306324fec3708b8708224594348869f016a1d0c2af8c2519ba0cf463f4049803601f40299179007616b400780490d021db404880970886031406581fb04ca03ec7e88fcf1dba17bc12d8029044e2f8c58891ed0bbe156c62a8bea81f700ec029807d0092024400d80fb204256b476f40fb841201f2065cecb1eee3dc439480ce818b03147e895691f9d031601595b720420b32048c00f0d02006c8bc823901c2049c0cf94130bc600d401991f108621a648b2817f0a0214c47dc841910be21cc41d83b10056) (q (ReplayFast.packedGroup 6 0x47ac06f8201023e030c057949d0b3a1a4a040c06d003602440608081236e021a0a8c06d001e29ca040c19902a602040c790ab07ea054404e81ae82a305440bb408182a602020d7c06d1d8d063e0368f5e82a706640a9818f21560fd41ff8d1303d5063e85583f5031e02740d7418f8aaa022c0fb415383fa06640c791b7013a0ffc123850502a6557c111424787fe3b4476185132abd07f60cc856900da3c620fbc06d1ea906be0368ec4834f08dc21d81170091066625181a7033245e4a9c860707fe06a476841998332128c04041998332494c11e81dd079e07d401b917102da17c4a978227052e47bc44e82512aad06662aa91790332069e07081fd2c2506660cc8ed32b6e3c020ccc08b026759f47ca40c18266010402f80c10036100c0d3850b0832217c8a0819909dd069e0368e408207483c0d783ce818303040fa81a70122006c0fb81028487506c8a941038206354471686b71d0d07de0d380910806142c0f5c41910be4504a9741a78036100c0d3885f083207ac09c41a7a282069a0f5c01b1a9a03040fa80910a463aac0e58e2b297a210427e81a780363a940ccd52f012104ce136805e81830244519801b0806030409c9497212a0ebc21a8e528183030402f80911466100c099806d02af142caaf8e348267142c20c885f10ca20ec3e2909507660ebc42980290862387c2fc80e10252075cb3785bd0dce3972060c09100363a942b48e548123024413682448123006c099815703ee46dc20180911a26106442f887303d60304929810503221ca4139419180da3ce2048d1b7006e480c251809082a71ca40a940918322401c7ff809104863baa0c8c4030322106442f825927be3dea0c8c5170a163ff20abc01b1cee064473a93a310be21cc72f850b026600dc0cb8157291a041c71141919cf2397c099819702ae00dc8b880d303ea006c73b93a310be450469b86f30be2183c3908e7f072e14cc0c88e7d035e19c48fc4191a7462184434885d0fb62194458885f1026450428583ff0322096c23e91f5260e138c46a4157803639dc73c850b07fe4f7c7264133803604cc1498403034e0f3c0cf81571fd23f9c0cc8ee282af091c28b8d512c163ba40ab885e848f35447fe41a7a2f20a4a099ce711aa239da00dc06d0036069c1238245001e001c2088d53089601bc00780071e4e04cc2018435281603fc430925110d211e2123c1a70036091c03680878146092c00780871529092e0078f2702663cac2b18403292d091e00d824580de07de007806d1e4103fe007827f1e1d028e0078b9a80bf003c131401b834e017c07f801b014607dcb5984a3052507e60fa8015239206c42ba85d50b3507de0fc9253024201b47ab818f1d85077611e85a524a5006e00d963f0526017c00d80c9ac7e00fe0a1924d0192463a00dc0ff00be069c01f81f70036215c39482152cfa214c0ee88a1107a158a00dc01b00aa04141228237086a0122122c7291ade022c75c851f1f91006e39482150036091428f81111e610916afa93190092210408b84fd09163b1a00dcd6f0116006c111c1111d7107deb3e806d1e2d00fe07f805f034e00fc0fb81cd833e07341e741f78e520e8c6b784431b62050c08e84b1259631cc2988741086a337201fc05f029e03fc0d3803f039a07dc7764209882200dc359826d00824e440be84f70716116446941f7842a07da0e6c411006e1acc1368041039907de6b785f12cfa0e248f6403f84da00fa07fc05f034e03fc0fb80a38a2e494c0828729014507e685583dd047a494c0fa826d00825c542d283cf006e1acc8b8920302de05b40b081672c0a0a5c1bd8c7283ef128c0f5c06d1e6d03fe10480ff2c7e09b4036803e82af21cc28b8107886e5a5207fc05f034e055c07f80c18e5201b478880c1080608dcace940a81ff09b40208107006e104435981cd0a2e07ac2018419113e03fa0f5c517086e100c20c885f10e65a52083c3cf033e145c2018443079e0e8c20c885f10ba450442280ff086e328408385310e8232ac26a8b2b1fdd03fe77580ff1d99041e6518ca10a621d04a0c8cab19522cac083415780be09b402081a71bba1a1c7ff806d1e6e00fc01b8157039b038409393910bb1055e7bd81cd1dcd051674188d90445017e0d3805f0412153a051c22702ad017e0f581a703ee1054051803711b21acc0a281f903ea06bca46825f028e59cc221921b0e821ca45f6805f15dd07e60d381eb03ee028c01b88d9028a09341238a3307461d0439482271785051674e85f1044e15a48f78e530052523471440a3814607dc0f581a704da01040fc866f028a1d0439481a7267e59cc2218ce484631a2c34b8581267907e60f580a303ee069c1fc83cf0e5207e40fa804d01c259cc2218cab08d61d020fcc3cf03d607dc0d3824d048e092c2338a332e39028e0fb814f03d609b40d3803f03ea17c4113840304da0104051866f028a0be475140a3879e3a7402691ef01c2028a0fbc1eb034e100c0fc803703ee5824a4682a91d3a063c71441f783ee088e75095691ca507e620182a9034e07ac0fc814f04da010474e8d491d423a0c100830d044e1644a7e8ea3072e589c29886792b86088c07096f92461088eb39844319022d3c3858355063a37ec62841f98b5a15541e781f903ee022c0fa804d01c238c48c28e2483f33a848c28e8283ef) (ReplayFast.packedGroup 6 0x6a041c5d31c9d010e00d800f25ea005c0218ea91aa23a2a021c3cf001e010c07085930252490c3e840438086020c00d800f25ea0fcc20180c1045a1db40179261039d030601580fd09ea0edc6a88e868107006c00792f5002e214c72784751cb5010e00d8017001e4bd47268e711cfa39dc9c683fb05e50076201801b002e007401b841100860f341e3808301d6030409f92f5019e00ac07f82cd1eb503fe00d92f5019e1614201812d15fe03fa096caff1e4d03062c280c081d7100c00e80430106104401b83cd1aa61164359801b0c0a30141f9848f01d60434096915681d7100c00e8411006e010c1e683c70b0a020c00d80171c6a391c12d821f1165030600d80171e7e3c4471c92f515fe3c82041c411006e0f341e3859d0b0a1acc00d8605180a003c8c692f5040219d4349838b028e0a7c150825106f60854af180c1010622cc01e40c18036005c72688b31cf9010e00e84030036010c07580c1027e4bd40a0806f01fd05060378f2681c7006c00b80e2827f38d40ca8e3e8183007402180c081d70074021803708221acc00d8605180a005c1f9848f018203ac97a810d025a033c07181c902662a52075c0c10036005c71a8e470276390a060c01b0d5638e2041ce532b5a387a021c4030036003c97a80c101d600f401b84110d661814602813f0056010c07096132722020c469838b02fa140420c885f107603be06883b1086a3a72021c02b0036003c97a8403088659cc1d88841107a206443084190a02092433b8397194e010c99782152441010e02180ef041104fe00d800f25ea07b4729413b84b6079a099c55904550076201801b000e003c97a801d01d60304099803d8036005c01e8e5a82674cfc007801b25ea100cb398133042a04ec0f68e288277100c9d08841107a206443092210832145c7294133801e110c00d867504024bd423282a103fe2e9c124966b19aa309c0b88345156103de07084c90252454c16d8013253503ae007801b25ea100c00b8e7d1c9a030473a80eb2815030600d809b87e6076200ec01b002e003c97a801d0806026c0f682751d39026e0078265003a006c97a83cf0806030407b809b045903de007820b00364bd400b8e5b1c623abc2ac82b7028217845bf40c1801e006c97a80c10136119a060c00f00364bd400b827a8137003c1e78265041614bc00d92f50806026c0978c1710a60adc716409b801e006c97a84750355007600d800f25ea005c73e8e7108ea39e200dc06f00da030407b91d30182007407b801b0136494c85583f509463d6420195ad02423b2204dc01b1c8a0074060809b00360074722801b1d3e145c07b84032b560294717409b8036355c04d8e2f291a132401b8ea71aa23a2204dc0f70036100ca9c94bd1d4e20f443084190a46051203dc2b7022e026c542807b05860b2c08082d52e59007600e80c18036003c796401d8266100c07b84a100360b34014802b1e3a396476b80e1024e485c042801d25ee0302099c403003603dc0998f591d3e3e64015813b0832217c41d9279076241142188f050402049c8f8413b8036140409d852320960e5c0ef413381ee100c00d8133005604fc20c885f107649e41d894bd0862054472290b71d9105468bc8e2f1d5a08042fc413f803604fc8db8e44827f148c00d9179027e05160aa8eb482673c748bc8e5881ef006c6f340afa40642fc070812722a60f8c3048175253607bc1bc9320813303ac598409180c2003a00dc069003502063ab88d2803701b400d8099001e0204b5980068037006c04c8081048a02bc46c809100da003c071840300de0e940078f0f1e4e157c11b8483040d038e0378f2e819f01bc787401b803602640a840af8132093a048d1b701210266040963f052602bc048809921560fd4929823d010258fc100801b2e2a11940ee81f90a6a493c0b0968902da460414b866f2882089c57040af810258fc149801b0102024404c90ab07ea08f4100846522b61d0429a822723b62ee204cc01b01220204b1f8403013202bc149963f22f23544b3e8db51f0902beb1f8293015e0262060d315020102be8bc8403055204ca04cc403013201b4b1f800722f258fc6a882a91fcd0266201819122f20aa47fe409180be01b404080af000e5acc05780810122006c04c840302ad02be00d80810122026420180af01825acc6da8e83271a211c41d80a5297a38a2060c0810122100c6da8e5325e60512057c01b0102024404c8081012202bcb59826d008254e46a88d3b054a3892057c0810402024420180af01ee0384094915300264a6c07185012abe354472740af8122100ca9c81a91c3d02662018e41015e026474d8729019e02947154099880602bcb598e851a9a09b40208201044e0304754866f23f2056414f825104ba5814ad1801302a6026471541538252482a04cc5f1005252f421c91ed108220e441f883d0a9a206442287ed10c24c1c9c5960b08da0262060cd4d080602bc113826d0082080431f825b29fa3aacb138679072e14cc0e595c3171e38ac1638029297a54ecaaa8840815f395484a8841107a206443094ff1d56589c12881a48123020400d8e77032e354404896b31ce1024672680911cea120c007820107fe354473888d901ee39f4b7e84430bde5a340c1825b04e2216c38f828113c102466a88e71001e34d469b8087879a)))) (q (q (ReplayFast.packedGroup 6 0x216443591fd0c961e1c23f83d90b1603c427440e7892a4a94a4e815b0ed251bc68340e386ce06e205fc1f5047e45c40b6816102ce41bc14b837b2bc501de0038e3d1cc6010403c87e5000e3a547498e730aaa389c21c83a50bde103c69e8d41297a20ac42084fd0f8a544437f80770a5e14cc7488e99026a122438e85b70b0e20c203bc0071ce6389c74a94bd108222c42f7840f074a10e47498555105612040148cd3042a047c6a1863f00ee3a449f9949d11a614e412891f523fa138426c8e992d4642ca03bc0071c4e047c74a8e931ce61554a5e884109fa544438c85ef081e0e9421c882b090213441ee88b104b647d43a381432bc501a603b806901b609b485b809680ef001c03b8f4900ee02fc03440cb805e47ec425887f109a22c42c4840f0e92032cb4740bf800e3a3c81290132dbe5c4c7f89027042a550203bc07700d10076094801c80ef001c85b863f1c7a398c7498e810b12001c1e790b71d0204a46a18593099203848c68a3d2a263a446ae960080d301dc03480bf01b7001c136800f1e9102fe07180db017e45e40038407217a098478a40e384da025a06fc26d001d036e8bc81c6817f09b48bc8a94812f001c0078e3c80ef001c03480bf01b6404c06d860501324bd476e8fcd012e11c4a06802900ed036e00380db01be3ed495881c681bf001c74080db81b64bd403740db800e11d474940bf80d202fc73a92f51f5102fe034806d000e3e9c049c00725623cd2034c00700d2404c0038069204a024c034863f0b1202fa03bc8470ab201da05fc0070886409c1e782550aaa328c9fc8ca480d301a4049407790760ed2034c00700ee01a40e390171de2406492280292e1d01a6003917900d101de0038e271d263a0403b94bc8133001c74740938126026205dc0071fe102668008fff230a3f9a049c0071ce645e479a4083800e3fea03fc0071fc901be003800f1e4901b60038e7280d33d3c8c28f4c80874a5c00c8286803b182486a401b847e020a003c06900de007400d90bd0086001c00e801b002e0b4c7364043803a006c85e801b002e001c7368cd1000e006c00b80431d42145c00e81f51cfa100cb0995ab1c61010e003801b002e3344036801b003a07d400380171cfa584c02180be80db006c00e823f03ea001c00b809900fd001e036800680bf0dcca32400780d2001a021c00f006e10448b886b301be02ea003c01d003642f402f801d003642f40498403002e0b4c02180db000e390c01b8435281645c4071886101a63924434950c81b7006c85e801705a608fc0fa84a1019e584c124967329da217c430883b10d249dc1d78e2d1c661534a8691c90183034c8b840438036005c00e82d3047e07d485e8093094238e473c80cf2c265bf459880431cfe218401b886906ee45c2049c01d003642f402f801d003642f406096b301b600dc00b81f5047e038c04980eb01ce03a46dc8e431c82057429e86e70e92341ca209589052d03a600d801d217a00dc071948d01fa03a427a40eb9c7e3a8ca4695331c51039e00e81f52d66006c00b823f006e104435981b301c645c406990bd080602ec6dc8e430a461b9ca8085f704b6219443088b110d2191c951847c817745c400d823f03ea1814602948d2b464a5c0b3801920de0e2c0a382970176578a071c01d22e2006c11f81f5002e19dc14d82a1071a0bf206dc01d018200dc00d90bd00de38e472f8e75291a568c00d83f3003a08fc0fa9297003212a2067c677265d030600e801b217a005c003805f03ea08fc1698099ac260f3c041d1a72555010e73f8e710a4608ca00ec06d00d2007201ec171184500e617a83b0803b007401c803d008646dc3548a6d01c60e9406780731735010e01e801d0072036a01ec01d0072006c97a8e391c6a390400384030a16106442f883b01a258fc72140398072010c00d800f25ea020c01e83cd0cea587c2219673194d00f6201801b001e4bd401c8083007a04e420c885f10ba20ec34d809927aa394a04cc02b01dd020e00d800f25ea005c73e80391cea02647264039808600dc00d800f25ea1814602801701060f3433a91eb2c3e00e406f80e7018203f439b83972c4e14cc3dc837b0ed609ac0e8869f170e4aba060c0830036010c00783cd0cea00e497a8e771cfe142c2998cb68107006c00792f5002e020c73e8e5b1d523abc01583b701823ada041c0830036003c97a8403025a03ac06080ff0e92347c43285f704b64ff2075c01b001e4bd475280eb04b6588c39b8677072e14cc10a82a12a0a233a096c01b001e4bd43028c051a5e3954a9c8e1f2c26481c1f540ff9d6254dc06840eb9d4a3aacaf680d08107006c00792f51cee142c00d800f25ea39dc7268017016639fc39b867702c5010e00d800f25ea100c00b8043010600f473e40838036003c97a804301fe020c09c86750402100c075802b0832217c409883b07620ecc21896730a9a038498e942b0bce08742c2830c81ff006c00792f50086005c07f8e7d1cb63a847548eaf2cf24d7207fc01b001e4bd4021812d01fe04bc7438e8301a245240e9412f8056006c00792f5080600bc9308ea51d3a14149ae95ab10be0aec71640ff8806214c7278e5301fe3952096c4031ce239d473b8e7901ff141409740eb9ce239d40f48e768087003c00d80430cea00e497a80c11d1a354475540c18386) (q (ReplayFast.packedGroup 6 0x4a42d6820101c2454c008802d034a182412a81748197128403480cb03b203f2065c06f001e1284034826d0082032c094863f01c259bc058827901ee06fc31f80ab02ae091600881c282af485c01b915302520384b3780b10c7e055c373805b0e920a5414890d502ea12fc9938b3700a22b6a0abc03722a6075c09480e12cde2ae404140ab87e604a4070966f0162544c1e78593082e116c92181d7145e02ac25c810d1616069455c8156837f05740e481cf0ab21b9c06881bf10820554102c7c5006e081207bc3f302520384b37852f0e2a132407b914b052a106c1478245046a2f1a13cc63f054e0e8c33d91d30106031c6f340b1916e51bc05840cb82521284034863f10a6039c09c80e1003a132430491d32cde04bc0ba80ff264e016c07f87490dce032c0a8803722a65154148822f8f6e2b6a03acfed0fad01be03a806f001e08ba03ac0750b5a12840348279002206aa13cc2a3094201a4011811304f109560988a8b04a90aa68e98de703920c4405642a380ea1284034827d8b5a004409c4075894201a403a827d001e1c04250806900ce12840348a391e4109f600780671e1d07660ad80b3947206ba03ac2a3094201a403a80b302b609f415440b3846a02cc123884f14f502ce11a80b30356156443794988167047c24a92a507e608d408985610106076405981c880eb128403482ad05563cec7638f65087201d2155d1d31e7a0aac75e42ad854e474c0d58de70557044c45242a9846a15840d742a78386018411542a3894201a40778a2b02710a7e8db8044853b01ac0fc42998ab200ac06b8109056e10e41da90d100050a4e11b802b1b0d0a2e12d828b044604cc103428b99a654fc01480ee808b011404c41bf837e5032140c52729b106fe42687c523e502e62c48b9c808b00fc0a78263007e011405c828b050206fca1f82650bde096c9d287dd1026089caf2820e85170114a1f82650bde01b410f819085035acc0a3421f81ae52f40c1c25b042502e601f804501d60a04b1f81bf028e00bc0c1821f01710a2611b85ef074a103c97990951a1620e4393871b108a1f9c9c584d5089e163c246428181d6064406b806d0872031608482b7018a0bca09dc06d2916028e420881921b901160a78263008a028c09d803700da09cc03b91710502037606e80e5050b170c8be92d7030a500a140c191005210e401b917101a608fc0fa80870c7e04242fb825b04260ed42a694452d3e06e486b857d049204d40d083092842517c3f4852729a2337c5a8886728ed084e0848439108220fc40c87ed257e000c005820d065a084a09dc08704ca01b412d82272a5e556466940a3810e11d40a3404581d601b409d8086807f01140348281007e58fc051403f82c600fc05196df2e2a07a40789569017500fe0ca8145017652f441c8845271a00fc0e94281813201a603491b7049501a6034804484ab060c05c4007800e0952092c007024909fe00384a4826b001c09a427d800e543a13dc007207509de003903684eb001c7024273800e34fa138c0071a7909ae0038e9684d3001c6a04265800e3a52130c0071bf109660038df484af001c7a8424f800e381a125c0071c7909260038e98848f001c77c4245800e3832119c0071c1108b60038d8e80f3001c03c422b800e40d2111c0071f1d087600390188417001c8174209800e3d3a103c0071df507f60038fc483f3001c7d341f7800e3f1a0f6c0071f7d07ae0038dc883d3001c81341e7800e40920efc0072055074e003902283a3001c74841cf800e40ca0e5c0071e9507260038ff28387001c7fa41af800e3cd20d5c0071dc906a60038dd6834b001c6ec4199800e3bda0cbc0071df906560038ef48323001c713418f800e3bfa0c6c0071d8105f60038eda82f3001c7fc4177800e40a20b8c007207d05b60038fc082cf001c7924165800e3d4a0b1c0071e9105860038fc282bb001c816415b800e3d320abc0071c010556003901482a3001c7c14147800e3a020a2c007202505060038fb4827f001c6f84139800e3de2097c0071f1504b60038f6e81ff001c7c940fd800e3c52078c0071f1103be0038ece81d7001c72840e9800e3e42073c0071b4d036e0038e62810f001c7494077800e350a034c00722f2003c6a18d3f010e001c007820122f234fc6a18e8100d204a407084c9039618240ba8e911d3204c49c692572d1d01a600391791d02389c739843900520ec441c8845271a0632022c00700ee01a402280db1d1e40947a48fbf2dbe5c54b898ff1204e3e2410a8268808b001c85b80971c7a0114728809b806e5232022c007216e3a4c739809b0252039c17b81351d32350c31f80e1003a132401b92030c1201140ba8e9100b61be414593270e92096c5ff40e78ab200ac10a85f704b65aac40a87ff107a2c7c1da81d7086217e204dc007005642dcb3f8e9480ef01dc13680db236e025a03bc06900ee001c7df8e8f1e924bd40038ef51fe200a4812902702f2334a049c49502ca46ba03bc00700ee0fd48bc8f251d823d348558f1501363d3c09980928137001c1fa90ab1e2a155c1154077800e01dc2078e931a7a350471e8e631c4e18fc01b80791ce61f8c014843904b6026c748811f092a4a9474c81350e92143407380e9076a15342ac8e5103ea08fc8b89287295903a62868749108220e441f88b110fa) (ReplayFast.packedGroup 6 0x7d42fb8437022a033c99a853513b5010e11f84a1033207d41698437019e05740d0853522b649740e7403b801e00c425080090036053c31f803b086a4bd401681d1047e140c0fa82d3019e04d40d0853519ae0164221403b80124bd403640318086053c01f804f005a002400d805d001e016411f81f5019e0684039803103ce2b9429a81df000e110c92e403180e6003c0a7803f009e00b431f804300ba002411f81f5019e068402c801b006200dc8b880d30022096c01d816f02e605a414b944100961d24373822e809700940c78439297a20fc3f69293271d00ee007823f03ea033c31f803b0a1a1d243738d0728822fca01dc00f006e45c4069823f03ea033c012818f087252f441f87ed009500c61f9800f2d8a08fc0fa80cf006218fc20b94ef048a0f3cb568035239201340d685770c2a00ec086813f206101ce004800f029e00fc027802d047e07d4021805d00b2009400d81d30332057421c94bd107220fc42287ed281a055401b917101a6012e94982868087053c01f804f005a002400d863f017606a4007808f047e07d410180cf0062012c01b95a3001e07d411f80428097069420b83cf0186012a004c08b001e128c0044027881e17bc39482408013022c0a7804f007e00241d2801b004e082c0398222804f10d41d285ef0e5200340978503162900362af9319046e565a004c08b001e379c00484a302710026007814f009e00fc39485ef0036072424181a5001a06ac07081270c1205d40988008801b140c2418437022e009c15b8b15001a03ca045c0df01160e940a7801b0126074401f82650a0610d42f787291629024e8e9800e811701040fc814f1bce17bc036801b039200b404580bb0a06120c11d81c1270e21c40d5946d013601fa045c14f005a01b4045808f834a0a92045cde70476103c0d5826f015a020c3eb87cf023e0e5c29988190fb605ec098825b042d01563f784b68037053c00d805500df128c007405580de4cfc02a814f0036003c97a804f007e032403ac24710a6069c1154055829e006c00785ad039a003c97a811d00aa085414540718b5a35bc024808b01dd01be0a7801b001e03240a7801b001e4bd46f38139046e17bc0e18557156d012e1f980928013103c0044049846e012201ed0a7016100ee2d681a280431014050401b8076019c01d802d0036012c02e933f001e18fc1698de72c1201fc0d58021086e045412d8229284a1f5c3e787d309fa20643ed87eb2c2e4c1c9d2803d0105012e025805d8b5a0044007404b8c7e003c05d96090a5e08e200dc02d0076006c0258435004a128431f800f00b207d4221805d006e45c4069801123a60ec411f80cf107e210c43587d929d6063c112921880bb003c0fa8245079e53bc8e98b41006a08fc06785a9034232942d98ca88097128400781c300b207d40d58443086e0454025803722e201746f3823f019e068404185190dce4fda02ec0212671012e0e1863f079e01fca778589006a16a4652401b808200ec016804b081e003c0fa80590036104401b86b322e2034c00891d3047e033c0d0805d0886001c0ef825b0bee4f743738841107e2fac6718b51116221ac14686470c9251dc3bc8c8280bb08fc8b881f5091e14bc1f980bf229656a4071401b80b2003c0fa83cf0036474a02cd621001d012e05d819d017614bc31f82388077037c022802d00965acc01b806d001e10d40fa809b22e2064406994bd107e21ac12d803b04ca08fc0678249026a146423f403b805200ea025c041008a00b402584d7028e4cfc03684a1001e10d412d863f05a609942f7802f04e209a403b81fb0b5a062c2078191088649dc420883909fa1f6c422958d00c64e2c26a8485090e01e4229858f0fca1f8c40488310fee0784392855b027a2d045a6861106aa175410a805880970114250863f00ee01b400783cf028e021c907843503ea1624171804d0b5203842218ca4807b002c09883970a6248da01dcaeb022e089c44e88a1213e1fac04a402d805a098c016824b01fa02cc0ad81af00ba58fc0e3402d801e00f4025802d00ea5c32016c04b007a00ec01680bb00ba051407080370435017601792610021012e022803d007601b41d2804b09064cfc0e8403d807600b407580e101e2103c31f811904b617dc08d9217267e1794218812f2b8648fc241890725e100ee01d824b005a058c0c6807101f900ee007803d005a00ec0778075011d00ee01e803b04fa01c402e4069886e023c3e787d30faa21143f5909700d2034c8f583cd057201fc6f3938b08da041a02ec02d007600f42d68011017500f601d802d012e01140c8843701d6080402e826504fe01b422182b7007a08549108815107a49da01ec67508ca07fc150966b04922a1428c803c80bb04ec0c8403b801e00b4136804100ba00ec03780cb035610d491393dc819701c4037408f84fe4ab2038c221011e4a32037c1950176489ca5e403b90a603c4077811500de04e493b94f9107220fc10a8845212e50347cb8151025e10440789277107e425c7cb812f086e039c03880ff0286126c1cb80cf0a621d640f7803a80e303c4038965880df474c09c406984fe0e7202ec19101d6021c099806c805b032c0168263035e16b4250801100d100b600780cb00de1284034826d008204a42d6802d0cea06d400881a50106132402e402d84fa))) (q (ReplayFast.packedGroup 6 0x71441b8755089603345d0847b11361b8caae402587c6105406b8439107e21ac00f8839108a23640a384d50b0a197c12885f10425007e338866f04920a0404340158322105424a810d0bda52f441f886b1072211421c802901ae00540a384d52716161422581c50492149c140847f010e1b8c10085e70a9a089cafc401580ee236404382810492071429687550896115c23d94110dc61eca002c001236e0052000c003000a07dc00281ed00ca007c00280db004a07f421a851b008207ac08887292d2601247e4887910ea04b42aa8819107a05841d888d900020504b90822702da126c1f84025803e001401d81fc800b007c03280050132009c0124039acfa03c2012c1e9032a00a406b8007297a210441f88190fda042496f83a10016049411e90d70a9a17c4113967b1b65001600f8003004a001413d80270006010c0cb4005800a009e0428121013a126c92992f702020c8c34690ad244a472a002c005040e042c06b84350a3615ec96f958124ee0e841ec800b108220641a383310421001628d8435000a00e4123810b00950016100866f086a146c55e804301de001411e9648804b007c0328265086a146c03e9692803f07e405d8de7002a007c0e48137013a14dc28d81ab0886035c21b8a3701ea2bb200fc00302f2007c0129683038604e42ab872901f20c6c24d92d4804b1054337808509364c4c090934925aa0f8c97b814925960bc45d090ad2d6a439a00fc51b009a06aa00ac06500d900261f6849516725aa2001c0090006009400a8027007d005600f8047002a0094004818d035e00a490f8841103242f417980fc808f000c00a8025001206340b382092b8a06ba013c06702cd005600f8015004a0024b5c822d1b1a103c1048469035e0e9483d80fd27664d5444e8481213e0fc200ac015004b01ac0018025004e01540be4027804e5ae400f402780d6000c0fe8027000600942f7821f02f900ee021817c804f007c85b801f004e009400182af03d607b421a93490936052c0a4802d007604b2016c0850242014c90585492a320bbc8fb8185069d009e004809c804b000c14e401f800600241314015800600240b340038006019400a40118022379a00dd1d31bcd005601380150006013c016801b001206bc0fa8025003e00dc2fb825b00a2058c21a83b11082206402385c280a309b40209171045a037200fc009035e000c012804f005a08fc2d6863f038e0f3cb568589281a211c426883b0f8a487ca4c81630a9a5a7c095401b8006002400d8003009e00b400a823f001206bc0c684390bee096ca5e8841107220fc40c88450fda50340e3803703ea03040129293003e011e0c082250419009e0018009003700440d74015800600248e981ae800b5a4c0388875000a4bb2001c0270036000c00a804724a6048497a851b086a0144103805581ae52f42fb81828097146c39495811f9215541234047a4a6048400492f5041217bc9298105086a08f40c68029297a20fc3f690d70e521534022c2272b3100560018027003600fc97a809f24a607a42f78121013e087c0ca4003804e18fc02e82d300060644013805d047e07d402280090496006c21a84a100ee09b402083a5081e18fc0428111002a00dca3085f7266a07440d9849b03ea45c407282ef25ee011c0a5805f052d0056004824b008a0444043851b094218fc0a383cf2d5a50342c4804b0172211c6528873014e12dc1a38c1a8007009c02e823f03ea0114004824b0a36006c21a80d702160054b7092db05661c6402a8002802b002412580450216035c28d84350c7e021ca5e93032ade0e8441c81d108960acc42281b927de06c4a069273002a1d140a34071ad26089cb50887880bb0114004824b0a36006c21a826500a317bcb49887910ea206441e83b1000a096c0f140438a3601c201cc08b0ac5009e00d800900a2017401c843500e6010c08892f50a3610d411180272d26120443c887525aa206441e885706360ec410a958680e703f497a82090bde1ca4006405d80a2006c01c80730a3610d497a807500ba4c64045c83f212e5a4a02ec05d040d01d697a851b01de088c038c7292b0100e6028803900360a7c12c826101e24bd4b1f81e905120512028c0510035017608580d7086a0f7a01dc0a3263100e600d800900a24bd401d90b700ba10d4038851b022201d401c822280eb35bc3948fc880e303f4149820880bb07a414980f08077014497a805d086a01cc088807500e2081c01d822280e74bd4004818d01fa069c104405d807e0a7c0ca81e7053203c2028c04501d6010e21a8039805600e200dc01b00865a0c036404b8b122a9200dc01b008609b402080090c7e01b40d781a525ea379c0888729009658fc03f912b0392126c9a48121010a052c0a4939301f6096c53e404ba5ea379c3948139046e04442f781c30746155c8b481c90242021424d93931599010e021804b001201b40d581af25ea146c6f3804d80fa041a025c045013e02ea021c01b001201b40d581af02724bd428d80b51bcd00ee06b84370189006e14f80ba8013003c00d814f0076013c01680090c7e00c61698058803718fc00d8009006200ec0a7804f005a128422180430906140c0258435004a08fc25081f5019e14d45d180511ee9012e018863f003600240a7803b009e00b425084430086140c207823f0356) (q (ReplayFast.packedGroup 6 0x9ac0bc803101d2002c0bb8435023208d435f400b801e00c407492f504d605e4070824f04661324094966f02e2016c33a827701a2156437380ab040a2102004c005000605e421c80070002003c97a826b022605e400792f503e209aa003c005000605e4003800f0001001e002800304f6001c002800100060024b8a967d01d100260048007000200140018177032e069c03780e8801346dc003c0050002000c13d8179012209aa002c017000e379c13a80050002003c005812701c218240bf933f000e000400780052e2a088c01590bf07ba00240f48e0304ea082c29a81bb0ce2087401b80ae801700040038de7000a00240f48435040e110c005806f0446081c01483b1107e1fb408e849b00f5002e0038009000a0004105855300220872003c00101be0004002800b002a4cfc0078041021e015c00d8729003217c400980070019004e0d581c30026079200cc13901de35bc01485f1008900560378000802735bc2ab8138801700240028001002a00641f0800b0b5a04749f98461009e053c007820104da19bc2518231002614d48ad874100361ca46778b5b00f21f9440481e12cfa0724228807e803700e405d40138cde08048fc93f329ce0e5cb13825d2c7256f4377801302024e4c185400b8002001408e800900320f849f994e707c60f7400a83cf001e128c0cf83a30886002c29a915b0e8232d42558d6f0d0d002e1cb867104ce483c12f800a803336c40004015800200140048011882604740078db1247a00dc1f083e30d66480c9f99639001614d4a4e82ef0b42299c076866521da05aa005c671243602043304009a36e0016000800f000a000400491d3034a09b4020800b054e0804337915323f2455401a8033054209340d286568017379c11480e10b5a016409c8557001602ec121802303ae1ca46b2400b9bce16b402c81390aae0e8c07081292cde020c01e86e71982031c5e083cf05221ada004c00900020a9c46c801100c206ac03f8409005e002c09c801500d202ea00ac00111b201fc01782a9082a066a005c8d900c201fc1d381a5040219bc8fc826d0082056437992230be202b4154825104ba1f5c3e7906f10324c5c8b8820f0902050c009969c801300042d691d3003606ac00481390036155c2614009834a09b402085f1020607d412f921b06c2020a002c00100da01dc1398265001e002c1fc8099000a06440048087040219bc8a9915524460944a9f80a501d5002613283f9013200140c8800100da16b402c8008800b0004007806d074a09cc03b8029297a20e44228005010e080446c866f028e47e4204802f03760eec26a81d10896161420a93170902050c17083ed09fe476432a8013003202240ea400580da00a4002400b8002003c132827300ee01b400580e1099204a400e81d12cde544c304824902ea30d400a80872c7e0804337814722a647e4979801323ee054c075401581c20234007826d029e16b42aa86e700b200f41d18a41192633cc03c82fb016e1f943f980d8801700040368191297a20e4422800b010e23640a38409005e4e341dd81d1089614bc20a9388801701b4132819100520004002c005001359f4075400580da15542d6800f04e601dc0fa85f10206097c1c59545052d0006000800304ae00040d78017041259f407e80010012058c00588d9038e00bc0d78017041217c401081cb000a08b46c6801502ce094c234801f031a048424d805325ee02f4016401f800200240b1802f002e082401081cb082a1024a5e88411072126c27e87db108a48ec031938b0506059200ac1fb082a19bc855823d05420a6c1f083e3083a09749278827061e1d54b218adf0325002e00080170412056c0058167160606ba005c001000a002400b820902c606bcb3e80fd02b6005c10481af0ac620fc84b886b086a08b46c6823d2156494c0fa81dd07ba0f841f18105079e51fc01b81cb22e2034ca7581650ce21d548b682a11742209a004d1b70006000412b80058002005c0d7824b23a6098a000c00100124bd4005806b00090026004800b802e00060358000800b000c0fb4001800a46dc0004005a27600048db800500130194001826a800b00048db800100ca002c132800500820054004866f082a45f40a492d7010a048c03b8219259659f41f180eb0cc2482cb1c4009801219c42478077024645f497b8149003e0f3c638401f810a048c124826500ee00dc39081f3003e03aa004c08704ca01dc091808522fa05240048135007a331c22483cf074600dc00fd20b050900268be81490a5a00241f185672349002620a8008802b01940028001001609940e8850f003e051c46c8087002a1554338853d026a236424a812322fa06dc97b803d029a10fc67b80cd20aa15e200fc1d1271a211c40981db25ae06040de401580ca07442878265000a021c2aa80150a7a04d467f90a319e900560328087001601dc0208001092a048c042917d25ae06dc00a92f7167e053425e843f087a131ca5783690dee1ecc05490e1030e437a00ac495024602148be81b725ee2cfc0a6843f087a52bc8fb82e90dee46d405480d5079e0624347400b800a010400080650322099406b8439297a210441f88190ff200540e8850f026e042496f83a102be002c19283391b6500560c880d7087252f441f886b003e01dc20a801507c6009404382810492) (ReplayFast.packedGroup 0 0xc0028007000200240cb800f25ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39186 : (runProg 6 (evenMask 217) (s39186,get4 s39186 0) p39186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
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
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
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
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h21 h30 h36 h38 h44 h56 h66 h68 h71 h77 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s39186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z7756 u98 98),(R u1 Z3 1)⟩,⟨(R u68 Z1034 68),Z4672,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1961 37),Z5587,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2738 101),(R Z6616 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z429 u13 13),Z3756,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1223 u56 56),Z5116,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2276,(R Z5721 u56 56),Z2276,Z2276⟩,⟨(R Z2909 u104 104),(R Z7001 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4124,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u27 Z1403 27),Z5315,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,(R Z5848 u56 56),Z2435,Z2435⟩,⟨(R u57 Z3112 57),Z7278,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z830,Z4416,Z830,Z830⟩,⟨(R u30 Z1620 30),Z5436,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2592 u98 98),Z6302,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3283,(R Z7529 u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z7794,(R u1 Z40 1)⟩,⟨(R u21 Z1101 21),Z4732,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u57 Z2080 57),Z5617,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2791,Z6905,Z2791,Z2791⟩⟩,⟨⟨Z497,Z3813,Z497,Z497⟩,⟨(R Z1253 u72 72),(R Z5148 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2329,(R Z5754 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2941 121),Z7025,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z702 77),Z4200,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u77 Z1489 77),Z5349,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨Z2451,Z6035,Z2451,Z2451⟩,⟨(R u30 Z3173 30),(R Z7424 u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z913,Z4480,Z913,Z913⟩,⟨Z1657,(R Z5470 u36 36),Z1657,Z1657⟩,⟨Z2639,(R Z6362 u98 98),Z2639,Z2639⟩,⟨Z3302,Z7561,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3639,Z7834,(R u68 Z177 68)⟩,⟨Z1137,Z5044,Z1137,Z1137⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5659 u56 56),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2817,Z6941,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z544 91),Z3841,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1353,(R Z5174 u56 56),Z1353,Z1353⟩,⟨Z2368,(R Z5776 u36 36),Z2368,Z2368⟩,⟨(R u121 Z2975 121),(R Z7194 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u77 Z753 77),Z4280,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u30 Z1515 30),(R Z5373 u36 36),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u57 Z2490 57),(R Z6071 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3208 u94 94),(R Z7452 u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u27 Z954 27),Z4544,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z5496,Z1799,Z1799⟩,⟨Z2675,Z6458,Z2675,Z2675⟩,⟨Z3321,(R Z7662 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z310 7) 8),Z3691,(R u8 (R u7 Z310 7) 8),(R u8 (R u7 Z310 7) 8)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5085,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R Z2221 u108 108),(R Z5689 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2856,Z6973,Z2856,Z2856⟩⟩,⟨⟨(R u68 Z602 68),Z3888,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1385 91),Z5214,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2394,Z5809,Z2394,Z2394⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7237,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z804,Z4344,Z804,Z804⟩,⟨(R u27 Z1565 27),Z5410,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2561,Z6174,Z2561,Z2561⟩,⟨Z3257,Z7480,Z3257,Z3257⟩⟩,⟨⟨(R Z1012 u4 4),(R Z4607 u56 56),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1891 101),Z5540,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2691,(R Z6552 u98 98),Z2691,Z2691⟩,⟨Z3388,Z7685,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3510,(R Z7760 u98 98),(R u1 Z11 1)⟩,⟨(R u21 Z1057 21),Z4688,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5594 u56 56),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2771,(R Z6624 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3775,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1232,(R Z5123 u56 56),Z1232,Z1232⟩,⟨(R u37 Z2287 37),(R Z5734 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2929 57),Z7006,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u30 Z683 30),Z4136,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1423 91),Z5321,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,Z5852,Z2439,Z2439⟩,⟨(R u121 Z3136 121),Z7282,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4432 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1631,Z5447,Z1631,Z1631⟩,⟨Z2600,(R Z6311 u98 98),Z2600,Z2600⟩,⟨(R Z3290 u56 56),(R Z7540 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7806 u104 104),(R u1 Z44 1)⟩,⟨(R u21 Z1105 21),(R Z4948 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2102 121),Z5623,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2795,Z6911,Z2795,Z2795⟩⟩,⟨⟨(R Z506 u66 66),Z3818,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5154 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2342,(R Z5758 u36 36),Z2342,Z2342⟩,⟨Z2946,Z7029,Z2946,Z2946⟩⟩,⟨⟨Z710,(R Z4216 u36 36),Z710,Z710⟩,⟨(R u30 Z1503 30),Z5356,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2455,Z6043,Z2455,Z2455⟩,⟨(R u30 Z3178 30),Z7429,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z920,Z4496,Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5479,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2645,Z6378,Z2645,Z2645⟩,⟨Z3306,(R Z7646 u98 98),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3645,Z7839,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R Z1144 u85 85),Z5066,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5670 u36 36),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z2830 u56 56),Z6945,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3861,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1357,Z5178,Z1357,Z1357⟩,⟨Z2374,(R (R Z5784 u36 36) u56 56),Z2374,Z2374⟩,⟨(R u121 Z2979 121),Z7199,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u77 Z763 77),Z4296,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u30 Z1519 30),(R Z5379 u36 36),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u121 Z2529 121),Z6080,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,(R Z7462 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z971 91),(R Z4560 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,(R Z5505 u56 56),Z1815,Z1815⟩,⟨Z2679,(R Z6464 u104 104),Z2679,Z2679⟩,⟨Z3337,(R Z7666 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z357 7) 8),Z3727,(R u8 (R u7 Z357 7) 8),(R u8 (R u7 Z357 7) 8)⟩,⟨(R Z1199 u71 71),Z5091,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 Z2227 44),Z5693,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2887,Z6978,Z2887,Z2887⟩⟩,⟨⟨(R Z614 u108 108),Z4060,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1390 91),Z5251,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,Z5814,Z2406,Z2406⟩,⟨(R u44 Z3072 44),(R Z7252 u98 98),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z810,Z4360,Z810,Z810⟩,⟨(R u27 Z1572 27),Z5415,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2567,Z6198,Z2567,Z2567⟩,⟨Z3262,Z7487,Z3262,Z3262⟩⟩,⟨⟨Z1016,Z4620,Z1016,Z1016⟩,⟨(R u101 Z1896 101),(R Z5555 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2698,(R Z6562 u98 98),Z2698,Z2698⟩,⟨Z3413,(R Z7736 u98 98),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3517,(R Z7765 u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4704,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1995 101),(R Z5604 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2778 u38 38),Z6658,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z475,Z3786,Z475,Z475⟩,⟨Z1240,Z5131,Z1240,Z1240⟩,⟨(R u101 Z2307 101),(R Z5739 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2933 121),(R Z7011 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4160,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1427 91),Z5331,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,(R Z5859 u56 56),Z2443,Z2443⟩,⟨(R u121 Z3143 121),(R Z7401 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z898,Z4448,Z898,Z898⟩,⟨Z1649,Z5457,Z1649,Z1649⟩,⟨Z2613,Z6326,Z2613,Z2613⟩,⟨Z3294,(R Z7544 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R Z7810 u104 104),(R u1 Z103 1)⟩,⟨(R u30 Z1110 30),(R Z5014 u36 36),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2117,Z5636,Z2117,Z2117⟩,⟨Z2799,Z6915,Z2799,Z2799⟩⟩,⟨⟨(R Z511 u66 66),Z3824,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5161 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2351 u38 38),(R (R Z5764 u36 36) u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2950 57),Z7033,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨(R u30 Z1507 30),Z5361,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2471,Z6054,Z2471,Z2471⟩,⟨Z3192,Z7433,Z3192,Z3192⟩⟩,⟨⟨(R Z930 u66 66),Z4512,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5487,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2651,Z6386,Z2651,Z2651⟩,⟨Z3310,(R Z7650 u98 98),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3661,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1148,Z5075,Z1148,Z1148⟩,⟨(R u44 Z2175 44),(R Z5676 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2839,(R Z6951 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨(R u27 Z1377 27),Z5184,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,Z5793,Z2379,Z2379⟩,⟨Z2998,Z7209,Z2998,Z2998⟩⟩,⟨⟨(R u8 Z779 8),Z4312,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1525 30),Z5387,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2548,Z6086,Z2548,Z2548⟩,⟨Z3239,(R Z7466 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4576 u36 36) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1878 37),Z5512,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2683,Z6482,Z2683,Z2683⟩,⟨Z3373,Z7676,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3742,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u8 Z1204 8),(R Z5098 u56 56),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2235 44),Z5700,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2894,(R Z6992 u98 98),Z2894,Z2894⟩⟩,⟨⟨(R u77 Z650 77),(R Z4084 u36 36),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1394,Z5286,Z1394,Z1394⟩,⟨Z2418,(R Z5824 u56 56),Z2418,Z2418⟩,⟨(R Z3099 u108 108),(R Z7257 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z819,Z4380,Z819,Z819⟩,⟨(R u91 Z1586 91),Z5424,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,(R Z6204 u104 104),Z2578,Z2578⟩,⟨Z3267,Z7506,Z3267,Z3267⟩⟩,⟨⟨(R u68 Z1025 68),Z4640,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5568 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6572 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3425,(R (R Z7742 u98 98) u104 104),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R Z7773 u104 104),(R u65 Z31 65)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R Z4719 u56 56),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5611 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2784,Z6682,Z2784,Z2784⟩⟩,⟨⟨Z483,Z3794,Z483,Z483⟩,⟨Z1249,(R Z5144 u56 56),Z1249,Z1249⟩,⟨(R u101 Z2316 101),(R Z5748 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2937 121),(R Z7015 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4184,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1446,Z5337,Z1446,Z1446⟩,⟨(R u44 Z2447 44),(R Z5870 u56 56),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3158,Z7406,Z3158,Z3158⟩⟩,⟨⟨Z908,Z4464,Z908,Z908⟩,⟨(R Z1653 u94 94),Z5463,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2626,Z6338,Z2626,Z2626⟩,⟨Z3298,Z7554,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R Z7814 u104 104),(R u65 Z129 65)⟩,⟨Z1114,Z5026,Z1114,Z1114⟩,⟨(R u44 Z2132 44),(R Z5647 u56 56),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2803,(R Z6936 u98 98),Z2803,Z2803⟩⟩,⟨⟨(R u27 Z528 27),Z3835,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u30 Z1325 30),Z5165,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2356,(R Z5771 u36 36),Z2356,Z2356⟩,⟨(R u57 Z2955 57),Z7188,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u7 Z742 7),Z4264,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u30 Z1511 30),Z5368,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2484 u108 108),Z6066,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3201,(R Z7448 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R Z935 u66 66),Z4528,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R Z1786 u36 36),Z5492,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6394,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3314,Z7655,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3668,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z5081,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨Z2214,Z5680,Z2214,Z2214⟩,⟨Z2851,Z6956,Z2851,Z2851⟩⟩,⟨⟨(R Z586 u4 4),Z3881,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1381 91),Z5190,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2385,Z5800,Z2385,Z2385⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7228 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4328,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1558 27),(R Z5399 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2557,Z6094,Z2557,Z2557⟩,⟨Z3247,Z7476,Z3247,Z3247⟩⟩,⟨⟨Z993,Z4592,Z993,Z993⟩,⟨(R u37 Z1885 37),Z5529,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2687,(R (R Z6540 u98 98) u104 104),Z2687,Z2687⟩,⟨Z3380,Z7680,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u8 (R Z379 u4 4) 8),Z3747,(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,⟨Z1212,(R Z5111 u56 56),Z1212,Z1212⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5708 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2903,(R Z6997 u98 98),Z2903,Z2903⟩⟩,⟨⟨(R u77 Z660 77),(R Z4108 u56 56),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u27 Z1399 27),(R Z5308 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,Z5841,Z2431,Z2431⟩,⟨(R Z3103 u108 108),(R Z7268 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z826,Z4400,Z826,Z826⟩,⟨(R u91 Z1596 91),Z5430,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2588 u98 98),Z6222,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3274,(R (R Z7523 u98 98) u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u68 Z1029 68),Z4656,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5577 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6607 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3472,(R (R Z7746 u98 98) u104 104),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R Z7757 u98 98),(R u1 Z5 1)⟩,⟨(R u68 Z1035 68),Z4676,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z5588 u36 36),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u101 Z2740 101),(R Z6618 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1228,(R Z5117 u36 36),Z1228,Z1228⟩,⟨(R u37 Z2278 37),Z5722,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2910 u104 104),Z7003,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4128,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u27 Z1404 27),Z5316,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2436 44),(R Z5849 u56 56),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u57 Z3117 57),Z7279,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4420,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u30 Z1621 30),Z5437,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2593 u98 98),Z6304,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R Z3285 u56 56),(R Z7531 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,(R Z7803 u104 104),(R u1 Z41 1)⟩,⟨(R u21 Z1102 21),(R Z4917 u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2093 121),Z5618,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2792,(R Z6907 u98 98),Z2792,Z2792⟩⟩,⟨⟨Z498,Z3814,Z498,Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5150 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2330,(R Z5755 u36 36),Z2330,Z2330⟩,⟨(R u121 Z2943 121),Z7026,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 Z704 77),Z4204,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5350,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u44 Z2452 44),Z6036,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u30 Z3174 30),Z7425,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z914,Z4484,Z914,Z914⟩,⟨(R Z1658 u94 94),Z5474,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2641,Z6366,Z2641,Z2641⟩,⟨Z3303,Z7564,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3641,Z7836,(R u68 Z187 68)⟩,⟨Z1140,(R Z5052 u56 56),Z1140,Z1140⟩,⟨(R (R Z2165 u98 98) u108 108),Z5661,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2824,Z6942,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z546 91),Z3854,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1354 u94 94),Z5175,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2369,(R (R Z5779 u36 36) u56 56),Z2369,Z2369⟩,⟨(R u121 Z2976 121),Z7196,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 Z754 77),Z4284,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u30 Z1516 30),(R Z5376 u36 36),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u121 Z2516 121),(R Z6072 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3209 u94 94),(R Z7453 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u91 Z964 91),Z4548,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1801,Z5497,Z1801,Z1801⟩,⟨Z2676,(R Z6461 u104 104),Z2676,Z2676⟩,⟨Z3325,(R Z7663 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z3692,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1196 u85 85),Z5086,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2222,Z5690,Z2222,Z2222⟩,⟨Z2857,(R Z6974 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z603,Z3890,Z603,Z603⟩,⟨(R u91 Z1387 91),Z5215,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,(R Z5811 u56 56),Z2401,Z2401⟩,⟨Z3052,(R Z7248 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z806,Z4348,Z806,Z806⟩,⟨(R u27 Z1566 27),(R Z5412 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2563,Z6178,Z2563,Z2563⟩,⟨Z3258,Z7482,Z3258,Z3258⟩⟩,⟨⟨(R Z1013 u4 4),(R Z4608 u56 56),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1892 101),(R Z5542 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2692,(R Z6554 u98 98),Z2692,Z2692⟩,⟨Z3392,Z7686,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R Z7762 u98 98),(R u1 Z15 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4692,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z5596,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6626 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3776,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1234,Z5127,Z1234,Z1234⟩,⟨(R u37 Z2290 37),Z5735,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2930 121),Z7007,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z684,Z4144,Z684,Z684⟩,⟨(R u91 Z1424 91),Z5322,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2440 44),(R Z5853 u56 56),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3137 121),Z7286,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z883,Z4436,Z883,Z883⟩,⟨Z1640,Z5448,Z1640,Z1640⟩,⟨Z2601,(R Z6312 u98 98),Z2601,Z2601⟩,⟨Z3291,(R Z7541 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3577,(R Z7807 u104 104),(R u1 Z45 1)⟩,⟨(R u30 Z1106 30),Z4965,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u121 Z2106 121),Z5624,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2796,Z6912,Z2796,Z2796⟩⟩,⟨⟨(R Z507 u66 66),Z3820,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R Z5759 u36 36),Z2345,Z2345⟩,⟨(R u57 Z2947 57),Z7030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z712,Z4228,Z712,Z712⟩,⟨(R u30 Z1504 30),Z5357,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2459,Z6044,Z2459,Z2459⟩,⟨Z3179,Z7430,Z3179,Z3179⟩⟩,⟨⟨Z922,(R Z4500 u56 56),Z922,Z922⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5480,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,Z6380,Z2646,Z2646⟩,⟨Z3307,(R Z7647 u98 98),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3647,Z7841,(R u68 (R Z191 u66 66) 68)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5067,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2170,Z5673,Z2170,Z2170⟩,⟨(R Z2831 u56 56),Z6947,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3862,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1358 u94 94),Z5180,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2376,(R (R Z5785 u36 36) u56 56),Z2376,Z2376⟩,⟨(R u121 Z2980 121),Z7203,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u77 Z766 77),(R Z4300 u56 56),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u30 Z1520 30),Z5383,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2537,Z6082,Z2537,Z2537⟩,⟨Z3232,(R Z7463 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u91 Z973 91),(R Z4564 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨Z2680,Z6470,Z2680,Z2680⟩,⟨Z3339,Z7673,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z361 7) 8),Z3729,(R u8 (R u7 Z361 7) 8),(R u8 (R u7 Z361 7) 8)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z5092 u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2229 44),Z5695,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2889,Z6979,Z2889,Z2889⟩⟩,⟨⟨(R u77 Z645 77),Z4064,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1391 91),(R Z5272 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2407,Z5816,Z2407,Z2407⟩,⟨Z3074,(R Z7253 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z813,Z4364,Z813,Z813⟩,⟨(R u91 Z1580 91),Z5417,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2568,(R Z6201 u104 104),Z2568,Z2568⟩,⟨Z3263,(R Z7502 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z1018 68),Z4624,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1898 101),Z5556,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2699,(R Z6564 u98 98),Z2699,Z2699⟩,⟨Z3415,(R Z7737 u98 98),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R Z7770 u104 104),(R u65 Z25 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4708,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z5606,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6662,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z478,Z3787,Z478,Z478⟩,⟨Z1242,Z5132,Z1242,Z1242⟩,⟨(R u101 Z2310 101),Z5740,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2934 121),(R Z7012 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4164,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1428 91),Z5334,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,Z5860,Z2444,Z2444⟩,⟨(R u121 Z3144 121),Z7402,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z901,Z4452,Z901,Z901⟩,⟨Z1650,(R Z5460 u56 56),Z1650,Z1650⟩,⟨Z2616,Z6328,Z2616,Z2616⟩,⟨Z3295,(R Z7545 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3616,(R Z7811 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1111,(R Z5018 u36 36),Z1111,Z1111⟩,⟨(R u44 Z2119 44),Z5637,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2800,Z6916,Z2800,Z2800⟩⟩,⟨⟨Z512,Z3825,Z512,Z512⟩,⟨Z1307,Z5162,Z1307,Z1307⟩,⟨(R Z2353 u38 38),(R Z5765 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2951 57),Z7034,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z731,Z4248,Z731,Z731⟩,⟨(R u30 Z1508 30),Z5364,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2477,Z6056,Z2477,Z2477⟩,⟨Z3195,(R Z7444 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z932 u66 66),(R Z4516 u36 36),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5488,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2656,Z6387,Z2656,Z2656⟩,⟨Z3311,(R Z7651 u98 98),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3663,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z5076,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u44 Z2179 44),Z5677,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2841,Z6953,Z2841,Z2841⟩⟩,⟨⟨Z565,Z3874,Z565,Z565⟩,⟨(R u91 Z1378 91),(R Z5187 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,Z5796,Z2380,Z2380⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7210,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4316,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1526 30),Z5388,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2551,Z6088,Z2551,Z2551⟩,⟨Z3240,(R Z7467 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z982 91),(R Z4580 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),Z5514,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2684,Z6486,Z2684,Z2684⟩,⟨Z3375,Z7677,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3743,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1206,Z5099,Z1206,Z1206⟩,⟨(R u44 Z2236 44),(R Z5702 u56 56),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2896,(R (R Z6993 u98 98) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u77 Z651 77),Z4088,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u27 Z1396 27),(R Z5294 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,Z5825,Z2427,Z2427⟩,⟨Z3100,Z7259,Z3100,Z3100⟩⟩,⟨⟨Z822,(R Z4384 u36 36),Z822,Z822⟩,⟨(R u91 Z1590 91),Z5425,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2580,Z6210,Z2580,Z2580⟩,⟨Z3268,Z7507,Z3268,Z3268⟩⟩,⟨⟨Z1026,Z4644,Z1026,Z1026⟩,⟨(R u101 Z1939 101),Z5569,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2712 37),Z6578,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3434,(R (R Z7743 u98 98) u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3525,(R Z7774 u104 104),(R u65 Z32 65)⟩,⟨(R u21 Z1098 21),(R Z4720 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2064,(R Z5612 u36 36),Z2064,Z2064⟩,⟨Z2786,Z6706,Z2786,Z2786⟩⟩,⟨⟨Z484,Z3799,Z484,Z484⟩,⟨(R Z1250 u72 72),Z5145,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 (R u77 Z2317 77) 101),(R Z5749 u56 56),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 Z2938 121),Z7022,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 Z698 77),Z4188,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1447,Z5340,Z1447,Z1447⟩,⟨(R u44 Z2448 44),(R Z5871 u56 56),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u30 Z3167 30),Z7407,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z909,Z4468,Z909,Z909⟩,⟨(R Z1654 u94 94),(R Z5467 u36 36),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2627,Z6340,Z2627,Z2627⟩,⟨Z3299,Z7555,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z7815 u104 104),(R u65 Z130 65)⟩,⟨(R u30 Z1115 30),Z5029,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2135,(R Z5648 u56 56),Z2135,Z2135⟩,⟨Z2804,Z6937,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z531 27),Z3837,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1331,Z5169,Z1331,Z1331⟩,⟨Z2358,(R Z5772 u36 36),Z2358,Z2358⟩,⟨(R u57 Z2956 57),Z7190,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u7 Z744 7),Z4268,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u30 Z1512 30),(R Z5369 u56 56),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2485 u104 104),Z6068,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3205,(R Z7449 u98 98),Z3205,Z3205⟩⟩,⟨⟨Z936,Z4532,Z936,Z936⟩,⟨(R Z1787 u36 36),Z5493,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6398,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3315,Z7657,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3670,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z5082,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R Z2217 u108 108),Z5684,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2853,Z6957,Z2853,Z2853⟩⟩,⟨⟨Z592,Z3882,Z592,Z592⟩,⟨(R u91 Z1382 91),Z5191,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z5803 u56 56),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7230 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u8 Z795 8),(R Z4332 u36 36),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2558,Z6096,Z2558,Z2558⟩,⟨Z3251,Z7477,Z3251,Z3251⟩⟩,⟨⟨Z1002,Z4595,Z1002,Z1002⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5530,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2688,(R Z6546 u98 98),Z2688,Z2688⟩,⟨Z3382,Z7681,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z406,Z3749,Z406,Z406⟩,⟨(R u8 Z1213 8),Z5112,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z5713 u36 36) u56 56),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R Z2906 u104 104),(R Z6998 u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4112,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u27 Z1400 27),(R Z5309 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2432,(R Z5843 u56 56),Z2432,Z2432⟩,⟨Z3105,(R Z7269 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z827 u72 72),Z4404,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1597 91),Z5431,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2589,Z6224,Z2589,Z2589⟩,⟨Z3276,(R Z7525 u98 98),Z3276,Z3276⟩⟩,⟨⟨(R u68 Z1031 68),(R Z4660 u56 56),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1958,(R Z5582 u56 56),Z1958,Z1958⟩,⟨(R u101 Z2729 101),(R Z6608 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3488,(R (R Z7747 u98 98) u104 104),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R Z7758 u98 98),(R u1 Z6 1)⟩,⟨Z1037,(R Z4680 u56 56),Z1037,Z1037⟩,⟨(R u37 Z1969 37),Z5589,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2753,(R Z6620 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3762,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1229,Z5118,Z1229,Z1229⟩,⟨(R u37 Z2281 37),Z5723,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z2911 u104 104),Z7004,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,⟨(R u91 Z1421 91),Z5318,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,Z5850,Z2437,Z2437⟩,⟨(R u57 Z3118 57),Z7280,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4424,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1622 30),Z5441,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2594,(R Z6309 u98 98),Z2594,Z2594⟩,⟨(R Z3288 u56 56),Z7533,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R Z7804 u104 104),(R u1 Z42 1)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4939,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u121 Z2096 121),Z5619,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2793,Z6908,Z2793,Z2793⟩⟩,⟨⟨Z501,Z3816,Z501,Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5152 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2339,(R Z5756 u36 36),Z2339,Z2339⟩,⟨(R u121 Z2944 121),Z7027,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 Z706 77),Z4208,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u30 Z1501 30),Z5352,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u44 Z2453 44),Z6041,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3175,(R Z7426 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z916,Z4488,Z916,Z916⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5475,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2642,(R Z6370 u104 104),Z2642,Z2642⟩,⟨Z3304,(R Z7643 u98 98),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3642,Z7837,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5064,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5663 u36 36),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z2827 u56 56),Z6943,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3858,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1355 u94 94),Z5176,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2371,(R Z5780 u36 36),Z2371,Z2371⟩,⟨(R u121 Z2977 121),Z7197,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,Z4288,Z757,Z757⟩,⟨(R u30 Z1517 30),(R Z5377 u36 36),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u121 Z2523 121),Z6077,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3210 u94 94),Z7455,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u91 Z967 91),Z4552,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,(R Z5499 u56 56),Z1813,Z1813⟩,⟨Z2677,(R Z6462 u104 104),Z2677,Z2677⟩,⟨Z3326,(R Z7664 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z355 7) 8),Z3694,(R u8 (R u7 Z355 7) 8),(R u8 (R u7 Z355 7) 8)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5089,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2224 44),Z5691,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2858,Z6976,Z2858,Z2858⟩⟩,⟨⟨(R u68 Z605 68),Z3891,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1388 91),Z5221,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2403,(R Z5812 u56 56),Z2403,Z2403⟩,⟨(R u44 Z3066 44),(R (R Z7249 u98 98) u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z807,Z4352,Z807,Z807⟩,⟨(R u27 Z1570 27),(R Z5413 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2564,Z6186,Z2564,Z2564⟩,⟨Z3259,Z7483,Z3259,Z3259⟩⟩,⟨⟨(R Z1014 u4 4),Z4612,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1894 101),Z5552,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2693,(R Z6558 u98 98),Z2693,Z2693⟩,⟨Z3394,(R (R Z7733 u98 98) u104 104),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3514,(R Z7763 u98 98),(R u1 Z16 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4696 u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5599,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6628 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,⟨Z1236,(R Z5128 u36 36),Z1236,Z1236⟩,⟨(R Z2299 u13 13),Z5736,(R Z2299 u13 13),(R Z2299 u13 13)⟩,⟨(R u121 Z2931 121),Z7008,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4148,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1425 91),(R Z5323 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2441 44),(R Z5857 u56 56),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 Z3138 121),Z7289,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z894,Z4440,Z894,Z894⟩,⟨Z1641,Z5451,Z1641,Z1641⟩,⟨Z2604,(R Z6318 u104 104),Z2604,Z2604⟩,⟨Z3292,(R Z7542 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z88,Z3603,(R Z7808 u104 104),Z88⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨(R u121 Z2109 121),(R Z5628 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2797,Z6913,Z2797,Z2797⟩⟩,⟨⟨(R Z509 u66 66),Z3821,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5158,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,(R Z5761 u36 36),Z2348,Z2348⟩,⟨(R u57 Z2948 57),Z7031,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z715,Z4236,Z715,Z715⟩,⟨(R u30 Z1505 30),(R Z5359 u56 56),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2464,Z6046,Z2464,Z2464⟩,⟨Z3186,Z7431,Z3186,Z3186⟩⟩,⟨⟨Z924,Z4504,Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5481,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,Z6382,Z2647,Z2647⟩,⟨Z3308,(R Z7648 u98 98),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3649,Z7847,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5070,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u44 Z2171 44),Z5674,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2832,(R Z6949 u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u91 Z557 91),Z3864,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1364 27),Z5181,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2377,Z5789,Z2377,Z2377⟩,⟨(R u121 Z2981 121),(R Z7205 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4304,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u30 Z1521 30),Z5384,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2541,Z6084,Z2541,Z2541⟩,⟨Z3233,(R Z7464 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z977 91),(R Z4568 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u68 Z1854 68),Z5507,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,Z6474,Z2681,Z2681⟩,⟨Z3341,Z7674,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z362 7) 8),Z3735,(R u8 (R u7 Z362 7) 8),(R u8 (R u7 Z362 7) 8)⟩,⟨Z1201,Z5096,Z1201,Z1201⟩,⟨(R u44 Z2230 44),Z5696,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2890,Z6980,Z2890,Z2890⟩⟩,⟨⟨(R u77 Z647 77),Z4068,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1392 91),Z5278,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,Z5820,Z2414,Z2414⟩,⟨Z3089,(R Z7254 u98 98),Z3089,Z3089⟩⟩,⟨⟨Z815,Z4368,Z815,Z815⟩,⟨(R u91 Z1584 91),(R Z5421 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2571,(R Z6202 u104 104),Z2571,Z2571⟩,⟨Z3264,Z7503,Z3264,Z3264⟩⟩,⟨⟨Z1019,Z4632,Z1019,Z1019⟩,⟨(R u101 Z1899 101),Z5557,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2700,(R Z6566 u98 98),Z2700,Z2700⟩,⟨Z3417,(R Z7738 u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R Z7771 u104 104),(R u65 Z26 65)⟩,⟨Z1095,(R Z4712 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1998 101),(R Z5608 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2780,Z6666,Z2780,Z2780⟩⟩,⟨⟨Z481,Z3789,Z481,Z481⟩,⟨Z1245,Z5135,Z1245,Z1245⟩,⟨(R u101 (R u77 Z2311 77) 101),(R Z5743 u56 56),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u121 Z2935 121),(R Z7013 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z689,(R Z4176 u56 56),Z689,Z689⟩,⟨(R u91 Z1429 91),Z5335,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,(R Z5863 u56 56),Z2445,Z2445⟩,⟨(R u121 Z3149 121),(R Z7403 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z904,(R Z4456 u56 56),Z904,Z904⟩,⟨Z1651,Z5461,Z1651,Z1651⟩,⟨Z2618,Z6336,Z2618,Z2618⟩,⟨Z3296,Z7552,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3619,(R Z7812 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1112 30),Z5021,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u44 Z2128 44),(R Z5639 u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2801,Z6932,Z2801,Z2801⟩⟩,⟨⟨(R u27 Z518 27),Z3830,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 Z1318 30),Z5163,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2354 u38 38),(R Z5768 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2952 57),Z7035,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u7 Z732 7),Z4256,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u30 Z1509 30),Z5366,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6062 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3196,(R (R Z7445 u98 98) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z933 u66 66),Z4520,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1737 u38 38),(R Z5490 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2662,Z6388,Z2662,Z2662⟩,⟨Z3312,(R Z7652 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3665,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u21 Z1152 21),Z5077,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2188,Z5678,Z2188,Z2188⟩,⟨Z2847,Z6954,Z2847,Z2847⟩⟩,⟨⟨Z566,Z3875,Z566,Z566⟩,⟨(R u91 Z1379 91),(R Z5188 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,(R Z5798 u56 56),Z2381,Z2381⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7211,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4320,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1553,Z5389,Z1553,Z1553⟩,⟨Z2553,Z6090,Z2553,Z2553⟩,⟨Z3245,Z7474,Z3245,Z3245⟩⟩,⟨⟨Z985,(R Z4584 u36 36),Z985,Z985⟩,⟨(R u37 Z1880 37),Z5519,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2685,(R Z6534 u98 98),Z2685,Z2685⟩,⟨Z3376,Z7678,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3745,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1207 8),Z5108,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2239 44),(R Z5703 u56 56),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2898,(R Z6995 u98 98),Z2898,Z2898⟩⟩,⟨⟨(R u77 Z656 77),Z4092,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u27 Z1397 27),Z5296,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,(R Z5839 u56 56),Z2429,Z2429⟩,⟨(R Z3101 u108 108),(R Z7266 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z824 u72 72),Z4392,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1591 91),(R Z5427 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2582,Z6214,Z2582,Z2582⟩,⟨Z3270,Z7508,Z3270,Z3270⟩⟩,⟨⟨(R u68 Z1027 68),Z4648,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1940 101),Z5570,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2714 37),(R Z6605 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3437,(R (R Z7744 u98 98) u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R Z7775 u104 104),(R u65 Z33 65)⟩,⟨(R u21 Z1099 21),Z4724,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u57 Z2067 57),(R (R Z5613 u36 36) u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2788,Z6902,Z2788,Z2788⟩⟩,⟨⟨Z485,Z3810,Z485,Z485⟩,⟨(R Z1251 u72 72),Z5146,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z5750,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z2939 121),Z7023,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u77 Z699 77),Z4192,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5341,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2449,Z6033,Z2449,Z2449⟩,⟨Z3169,Z7408,Z3169,Z3169⟩⟩,⟨⟨Z910,Z4472,Z910,Z910⟩,⟨(R Z1655 u94 94),(R Z5468 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2630,Z6353,Z2630,Z2630⟩,⟨Z3300,Z7556,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3635,(R Z7816 u104 104),(R u68 Z175 68)⟩,⟨Z1133,Z5033,Z1133,Z1133⟩,⟨Z2150,(R Z5649 u56 56),Z2150,Z2150⟩,⟨Z2805,(R Z6938 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z534,Z3839,Z534,Z534⟩,⟨Z1347,Z5171,Z1347,Z1347⟩,⟨Z2366,(R Z5774 u36 36),Z2366,Z2366⟩,⟨(R u121 Z2973 121),(R Z7192 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z747 u13 13),Z4272,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u30 Z1513 30),Z5370,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6069 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R Z3206 u94 94),(R Z7450 u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u27 Z941 27),Z4536,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1788 u36 36),Z5494,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6454 u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3316,Z7658,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3689,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1181,Z5083,Z1181,Z1181⟩,⟨(R Z2219 u108 108),Z5687,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2854,Z6958,Z2854,Z2854⟩⟩,⟨⟨(R u68 Z593 68),Z3883,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1383 91),Z5192,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,Z5805,Z2389,Z2389⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7232,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4336,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1560 27),(R Z5404 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2559,Z6098,Z2559,Z2559⟩,⟨Z3252,Z7478,Z3252,Z3252⟩⟩,⟨⟨Z1004,Z4596,Z1004,Z1004⟩,⟨(R u101 Z1889 101),Z5534,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2689,(R Z6548 u98 98),Z2689,Z2689⟩,⟨Z3384,Z7682,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3750,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u8 Z1215 8),Z5113,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5715 u36 36),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2907,(R Z6999 u98 98),Z2907,Z2907⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4116,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u27 Z1401 27),Z5313,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2433,Z5845,Z2433,Z2433⟩,⟨(R u57 Z3106 57),(R Z7270 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4408 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1598 91),Z5432,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2590 u98 98),Z6226,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3277,(R Z7527 u98 98),Z3277,Z3277⟩⟩,⟨⟨(R u68 Z1032 68),Z4664,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1959 37),(R Z5583 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2732 101),(R Z6610 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3489,(R Z7754 u98 98),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3509,(R Z7759 u98 98),(R u1 Z10 1)⟩,⟨(R u21 Z1044 21),Z4684,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1970 37),Z5591,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2758,(R Z6622 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1231,Z5119,Z1231,Z1231⟩,⟨(R u37 Z2284 37),Z5730,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2916 57),Z7005,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z682,Z4135,Z682,Z682⟩,⟨(R u91 Z1422 91),Z5320,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,Z5851,Z2438,Z2438⟩,⟨(R u121 Z3132 121),Z7281,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4428,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1626,Z5443,Z1626,Z1626⟩,⟨Z2595,(R Z6310 u98 98),Z2595,Z2595⟩,⟨(R Z3289 u56 56),Z7536,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z7805 u104 104),(R u1 Z43 1)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4940,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u121 Z2100 121),(R Z5621 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2794,(R Z6909 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z504,Z3817,Z504,Z504⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5153 u36 36) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,(R (R Z5757 u36 36) u56 56),Z2341,Z2341⟩,⟨(R u121 Z2945 121),Z7028,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z708,Z4212,Z708,Z708⟩,⟨(R u30 Z1502 30),Z5354,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u44 Z2454 44),Z6042,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u30 Z3176 30),Z7428,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z918,Z4492,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5477 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2644,(R Z6372 u104 104),Z2644,Z2644⟩,⟨Z3305,(R (R Z7644 u98 98) u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3644,Z7838,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5065,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2168 u98 98),(R Z5669 u36 36),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z2829 u56 56),Z6944,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3860,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1356 u94 94),Z5177,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2372,(R (R Z5783 u36 36) u56 56),Z2372,Z2372⟩,⟨(R u121 Z2978 121),Z7198,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z760,Z4292,Z760,Z760⟩,⟨(R u30 Z1518 30),(R (R Z5378 u36 36) u56 56),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 Z2525 121),Z6078,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3211,Z7458,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z970 91),(R Z4556 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1814,(R Z5503 u56 56),Z1814,Z1814⟩,⟨Z2678,(R Z6463 u104 104),Z2678,Z2678⟩,⟨Z3327,(R Z7665 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z356 7) 8),Z3726,(R u8 (R u7 Z356 7) 8),(R u8 (R u7 Z356 7) 8)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5090,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2226 44),Z5692,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2886,Z6977,Z2886,Z2886⟩⟩,⟨⟨(R u68 Z608 68),Z4052,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1389 91),Z5249,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,(R Z5813 u56 56),Z2404,Z2404⟩,⟨(R u44 Z3069 44),(R Z7251 u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z809,(R Z4356 u56 56),Z809,Z809⟩,⟨(R u27 Z1571 27),(R Z5414 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2565,(R Z6194 u98 98),Z2565,Z2565⟩,⟨Z3260,Z7486,Z3260,Z3260⟩⟩,⟨⟨(R Z1015 u4 4),Z4616,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1895 101),Z5553,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2695,(R Z6560 u98 98),Z2695,Z2695⟩,⟨Z3403,(R Z7735 u98 98),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3515,(R Z7764 u98 98),(R u1 Z17 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4700,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5601,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6654,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z471,Z3784,Z471,Z471⟩,⟨Z1238,Z5129,Z1238,Z1238⟩,⟨(R u101 Z2304 101),Z5737,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2932 121),(R Z7010 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z686,Z4156,Z686,Z686⟩,⟨(R u91 Z1426 91),Z5329,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2442 44),(R Z5858 u56 56),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u121 Z3142 121),Z7399,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z896,Z4444,Z896,Z896⟩,⟨Z1642,Z5452,Z1642,Z1642⟩,⟨Z2606,(R Z6320 u104 104),Z2606,Z2606⟩,⟨Z3293,(R Z7543 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3604,(R Z7809 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1109 30),(R Z5013 u36 36),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2112,(R Z5634 u56 56),Z2112,Z2112⟩,⟨Z2798,Z6914,Z2798,Z2798⟩⟩,⟨⟨(R Z510 u66 66),Z3823,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5159,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2350 u38 38),(R Z5763 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2949 57),Z7032,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4240 u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1506 30),Z5360,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2465,Z6048,Z2465,Z2465⟩,⟨Z3187,Z7432,Z3187,Z3187⟩⟩,⟨⟨Z927,Z4508,Z927,Z927⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5484 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2649,Z6385,Z2649,Z2649⟩,⟨Z3309,(R Z7649 u98 98),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z247,Z3651,Z7849,Z247⟩,⟨(R Z1147 u94 94),Z5072,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2172 44),Z5675,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2837,Z6950,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z558 91),Z3866,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1371 27),(R Z5183 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2378,(R Z5792 u56 56),Z2378,Z2378⟩,⟨(R u121 Z2982 121),(R Z7207 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z777,Z4308,Z777,Z777⟩,⟨(R u30 Z1524 30),(R Z5386 u56 56),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2547,Z6085,Z2547,Z2547⟩,⟨Z3234,(R Z7465 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z979 91),(R Z4572 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5508,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2682,Z6478,Z2682,Z2682⟩,⟨Z3372,Z7675,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z363 7) 8),Z3739,(R u8 (R u7 Z363 7) 8),(R u8 (R u7 Z363 7) 8)⟩,⟨Z1202,Z5097,Z1202,Z1202⟩,⟨(R u44 Z2233 44),(R Z5698 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2892,Z6981,Z2892,Z2892⟩⟩,⟨⟨(R u77 Z648 77),Z4080,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u91 Z1393 91),Z5283,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z5821,Z2415,Z2415⟩,⟨Z3096,(R Z7255 u98 98),Z3096,Z3096⟩⟩,⟨⟨Z816,Z4372,Z816,Z816⟩,⟨(R u91 Z1585 91),Z5422,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2574,(R Z6203 u104 104),Z2574,Z2574⟩,⟨Z3265,(R Z7504 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u68 Z1021 68),(R Z4636 u56 56),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1901 101),Z5566,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),(R Z6570 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3420,(R Z7740 u98 98),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R Z7772 u104 104),(R u65 Z27 65)⟩,⟨(R u21 Z1096 21),(R Z4716 u56 56),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5610 u36 36),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2781,Z6670,Z2781,Z2781⟩⟩,⟨⟨Z482,Z3792,Z482,Z482⟩,⟨(R Z1248 u72 72),(R Z5138 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2313 101),(R Z5747 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2936 121),(R Z7014 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4180,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1430 91),(R Z5336 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2446 44),(R Z5869 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3155,Z7405,Z3155,Z3155⟩⟩,⟨⟨Z906,Z4460,Z906,Z906⟩,⟨Z1652,Z5462,Z1652,Z1652⟩,⟨Z2621,Z6337,Z2621,Z2621⟩,⟨Z3297,Z7553,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,(R Z7813 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1113 30),Z5022,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u44 Z2130 44),Z5641,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2802,Z6934,Z2802,Z2802⟩⟩,⟨⟨(R u27 Z522 27),Z3833,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u30 Z1324 30),Z5164,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2355 u38 38),(R (R Z5770 u36 36) u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2953 57),Z7036,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u7 Z733 7),Z4260,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u30 Z1510 30),Z5367,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6064 u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3198,(R Z7447 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z934 u66 66),Z4524,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1765,Z5491,Z1765,Z1765⟩,⟨(R (R Z2668 u36 36) u56 56),Z6390,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3313,Z7654,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3666,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u7 Z1158 7),Z5079,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨Z2207,Z5679,Z2207,Z2207⟩,⟨Z2850,Z6955,Z2850,Z2850⟩⟩,⟨⟨(R u44 Z578 44),Z3880,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1380 91),(R Z5189 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z5799,Z2382,Z2382⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7212,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4324,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1554 27),Z5395,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2554,Z6092,Z2554,Z2554⟩,⟨Z3246,Z7475,Z3246,Z3246⟩⟩,⟨⟨Z989,(R Z4588 u36 36),Z989,Z989⟩,⟨(R u37 Z1883 37),Z5525,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2686,(R (R Z6538 u98 98) u104 104),Z2686,Z2686⟩,⟨Z3378,Z7679,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3746,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1209 8),Z5109,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2242 44),Z5705,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2900,(R Z6996 u98 98),Z2900,Z2900⟩⟩,⟨⟨(R u77 Z657 77),Z4096,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u27 Z1398 27),Z5297,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,Z5840,Z2430,Z2430⟩,⟨(R Z3102 u108 108),(R Z7267 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z825 u72 72),Z4396,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1592 91),Z5428,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6218,Z2585,Z2585⟩,⟨Z3271,Z7509,Z3271,Z3271⟩⟩,⟨⟨Z1028,Z4652,Z1028,Z1028⟩,⟨(R u101 Z1941 101),Z5574,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6606 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3460,(R (R Z7745 u98 98) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3550,Z7789,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4728,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u57 Z2076 57),(R Z5615 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2790,Z6903,Z2790,Z2790⟩⟩,⟨⟨Z488,Z3811,Z488,Z488⟩,⟨(R Z1252 u72 72),Z5147,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z5753 u36 36),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z2940 121),Z7024,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z701 77),Z4196,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5345,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2450,Z6034,Z2450,Z2450⟩,⟨Z3172,Z7410,Z3172,Z3172⟩⟩,⟨⟨Z911,(R Z4476 u36 36),Z911,Z911⟩,⟨(R Z1656 u94 94),(R (R Z5469 u36 36) u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2632,Z6354,Z2632,Z2632⟩,⟨Z3301,Z7557,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3637,(R Z7817 u104 104),(R u68 Z176 68)⟩,⟨Z1134,Z5039,Z1134,Z1134⟩,⟨Z2162,Z5656,Z2162,Z2162⟩,⟨Z2806,Z6940,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3840,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1348,Z5172,Z1348,Z1348⟩,⟨Z2367,(R (R Z5775 u36 36) u56 56),Z2367,Z2367⟩,⟨(R u121 Z2974 121),Z7193,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u77 Z751 77),(R Z4276 u36 36),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u30 Z1514 30),Z5371,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6070 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R Z3207 u94 94),(R Z7451 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u27 Z945 27),(R Z4540 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1797,(R Z5495 u56 56),Z1797,Z1797⟩,⟨Z2674,(R Z6456 u98 98),Z2674,Z2674⟩,⟨Z3317,(R Z7661 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z308 7) 8),Z3690,(R u8 (R u7 Z308 7) 8),(R u8 (R u7 Z308 7) 8)⟩,⟨Z1183,(R Z5084 u56 56),Z1183,Z1183⟩,⟨(R Z2220 u108 108),Z5688,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2855,(R Z6972 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u68 Z596 68),Z3885,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1384 91),Z5206,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,Z5808,Z2392,Z2392⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7235,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z800,Z4340,Z800,Z800⟩,⟨(R u27 Z1564 27),(R Z5408 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,Z6100,Z2560,Z2560⟩,⟨Z3253,Z7479,Z3253,Z3253⟩⟩,⟨⟨Z1011,Z4600,Z1011,Z1011⟩,⟨(R u101 Z1890 101),(R Z5538 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2690,(R Z6550 u98 98),Z2690,Z2690⟩,⟨Z3385,Z7683,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3754,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u8 Z1218 8),Z5115,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5719,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z2908 u104 104),(R Z7000 u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4120,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u27 Z1402 27),Z5314,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,(R Z5847 u56 56),Z2434,Z2434⟩,⟨(R u57 Z3111 57),(R Z7271 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4412,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1606,(R Z5433 u36 36),Z1606,Z1606⟩,⟨(R Z2591 u98 98),Z6294,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3280,(R Z7528 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z1033,Z4668,Z1033,Z1033⟩,⟨(R u37 Z1960 37),Z5585,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2734 101),(R Z6614 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3491,(R Z7755 u98 98),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39186 ok39186)
